"""Finite witnesses for the profile-indexed calculus in NPlayerEngine.lean.

The checker infers each conclusion from a rule, its arguments and earlier lines.
Line references compress the file. Transcript costs charge every occurrence of a
premise, including repeated references, as in NPf. They are not Python runtimes.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations


TOP, BOT = ("top",), ("bot",)
C, D = ("const", "C"), ("const", "D")


def atom(i, action="C"):
    return ("plays", i, action)


def imp(x, y):
    return ("impl", x, y)


def box(k, phi):
    return ("box", k, phi)


def fold(tag, items, tail):
    for item in reversed(items):
        tail = (tag, item, tail)
    return tail


def conjunction(items):
    return fold("and", items, TOP)


def guard(neighbors, threshold):
    # Mathlib List.sublistsLen visits the branches omitting earlier vertices first.
    terms = [conjunction([atom(i) for i in subset])
             for subset in reversed(list(combinations(sorted(neighbors), threshold)))]
    return fold("or", terms, BOT)


def search(k, phi, yes=C, no=D):
    return ("search", k, phi, yes, no)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def numeral(k):
    require(type(k) is int and k >= 0, "expected a natural number")
    return max(1, k.bit_length())


@lru_cache(maxsize=65536)
def size(term, profile=()):
    tag, *args = term
    if tag in {"top", "bot"}:
        require(not args, "nullary formula")
        return 1
    if tag == "const":
        require(len(args) == 1 and args[0] in ("C", "D"), "invalid action")
        return 1
    if tag == "plays":
        i, action = args
        require(type(i) is int and i >= 0 and action in ("C", "D"), "invalid atom")
        if not profile:
            return 1
        require(i < len(profile), "player index out of range")
        return size(profile[i]) + 1
    if tag in {"and", "or", "impl"}:
        left, right = args
        return 1 + size(left, profile) + size(right, profile)
    if tag in {"box", "diag"}:
        budget, body = args
        return numeral(budget) + 1 + size(body, profile)
    if tag == "search":
        budget, phi, yes, no = args
        return numeral(budget) + 1 + size(phi) + size(yes) + size(no)
    if tag == "ite":
        test, action, yes, no = args
        require(action in ("C", "D"), "invalid comparison")
        return 1 + size(test) + size(yes) + size(no)
    raise ValueError(f"unknown syntax {tag}")


def unpack(t, tag):
    require(t[0] == tag, f"expected {tag} constructor")
    return t[1:]


@dataclass(frozen=True)
class Judgement:
    formula: tuple
    cost: int


def check_line(profile, rule, args, premises):
    """Infer a minimally costed instance of one of the 18 primitive NPf rules."""
    arities = {"mp": 2, "implTrans": 2, "impS2": 2, "andIntroImp": 2,
               "boxIntro": 1, "diagF": 1, "diagB": 1, "topIntro": 0,
               "implTop": 0, "andLeft": 0, "andRight": 0, "orLeft": 0,
               "orRight": 0, "axKf": 0, "box4": 0, "boxMono": 0,
               "constBranch": 0, "searchBranch": 0}
    require(rule in arities and len(premises) == arities[rule], "rule/premise count")
    argc = {"implTop": 1, "andLeft": 2, "andRight": 2, "orLeft": 2,
            "orRight": 2, "boxIntro": 1, "axKf": 5, "box4": 3,
            "boxMono": 3, "diagF": 1, "diagB": 1, "constBranch": 2,
            "searchBranch": 1}
    require(len(args) == argc.get(rule, 0), "rule argument count")
    forms = [p.formula for p in premises]
    charge = sum(p.cost for p in premises)
    if rule == "mp":
        left, right = unpack(forms[0], "impl")
        require(left == forms[1], "modus ponens antecedent")
        result = right
    elif rule == "implTrans":
        left, middle = unpack(forms[0], "impl")
        middle2, right = unpack(forms[1], "impl")
        require(middle == middle2, "transitivity midpoint")
        result = imp(left, right)
    elif rule == "impS2":
        left, consequence = unpack(forms[0], "impl")
        middle, right = unpack(consequence, "impl")
        require(forms[1] == imp(left, middle), "impS2 premise")
        result = imp(left, right)
    elif rule == "andIntroImp":
        left, a = unpack(forms[0], "impl")
        left2, b = unpack(forms[1], "impl")
        require(left == left2, "conjunction antecedents")
        result = imp(left, ("and", a, b))
    elif rule == "topIntro":
        result = TOP
    elif rule == "implTop":
        result = imp(args[0], TOP)
    elif rule in ("andLeft", "andRight"):
        a, b = args
        result = imp(("and", a, b), a if rule == "andLeft" else b)
    elif rule in ("orLeft", "orRight"):
        a, b = args
        result = imp(a if rule == "orLeft" else b, ("or", a, b))
    elif rule == "boxIntro":
        k, = args
        require(premises[0].cost <= k, "necessitation exceeds box budget")
        charge = k  # Budget weakening before necessitation pays the larger budget.
        result = box(k, forms[0])
    elif rule == "axKf":
        a, b, c, phi, psi = args
        require(a + b + size(psi, profile) <= c, "K budget")
        result = imp(box(a, imp(phi, psi)), imp(box(b, phi), box(c, psi)))
    elif rule == "box4":
        a, b, phi = args
        require(a + size(box(a, phi), profile) <= b, "box4 budget")
        result = imp(box(a, phi), box(b, box(a, phi)))
    elif rule == "boxMono":
        a, b, phi = args
        require(a <= b, "decreasing box")
        result = imp(box(a, phi), box(b, phi))
    elif rule in ("diagF", "diagB"):
        g, = args
        left, phi = unpack(forms[0], "impl")
        _, target = unpack(left, "box")
        require(target == phi, "diagonal rule needs a matching held premise")
        diagonal = ("diag", g, phi)
        unfolded = imp(box(g, diagonal), phi)
        result = imp(diagonal, unfolded) if rule == "diagF" else imp(unfolded, diagonal)
    elif rule in ("constBranch", "searchBranch"):
        i = args[0]
        require(type(i) is int and 0 <= i < len(profile), "source index")
        if rule == "constBranch":
            action, = unpack(profile[i], "const")
            result = imp(args[1], atom(i, action))
        else:
            k, phi, yes, no = unpack(profile[i], "search")
            action, = unpack(yes, "const")
            unpack(no, "const")
            result = imp(box(k, phi), atom(i, action))
    return Judgement(result, charge + size(result, profile))


@dataclass(frozen=True)
class Line:
    rule: str
    args: tuple
    refs: tuple


class Transcript:
    def __init__(self, profile):
        self.profile = profile
        self.lines = []
        self.proved = []

    def emit(self, rule, *args, refs=()):
        require(all(type(i) is int and 0 <= i < len(self.lines) for i in refs),
                "forward or missing reference")
        judgement = check_line(self.profile, rule, args, [self.proved[i] for i in refs])
        self.lines.append(Line(rule, args, refs))
        self.proved.append(judgement)
        return len(self.lines) - 1

    def trans(self, left, right):
        return self.emit("implTrans", refs=(left, right))

    def mp(self, premise, antecedent):
        return self.emit("mp", refs=(premise, antecedent))

    def boxed(self, proof, k=None):
        return self.emit("boxIntro", self.proved[proof].cost if k is None else k, refs=(proof,))

    def lift(self, implication, a, b):
        """Derive box_a(phi) -> box_b(psi) via internalized modus ponens."""
        line = self.proved[implication]
        phi, psi = unpack(line.formula, "impl")
        dist = self.emit("axKf", line.cost, a, b, phi, psi)
        return self.mp(dist, self.boxed(implication))

    def lob(self, reflection, g):
        """Construct the explicit bounded Löb derivation (BoundedGL.bloeb)."""
        antecedent, phi = unpack(self.proved[reflection].formula, "impl")
        fb, phi2 = unpack(antecedent, "box")
        require(phi == phi2, "reflection formula")
        df = self.emit("diagF", g, refs=(reflection,))
        db = self.emit("diagB", g, refs=(reflection,))
        diagonal, unfolded = unpack(self.proved[df].formula, "impl")
        n3 = self.proved[df].cost + g + size(unfolded, self.profile)
        h2 = self.lift(df, g, n3)
        n4 = g + size(box(g, diagonal), self.profile)
        n5 = n3 + n4 + size(phi, self.profile)
        k2 = self.emit("axKf", n3, n4, n5, box(g, diagonal), phi)
        four = self.emit("box4", g, n4, diagonal)
        h6 = self.emit("impS2", refs=(self.trans(h2, k2), four))
        h6p = self.trans(h6, self.emit("boxMono", n5, fb, phi))
        h_e = self.trans(h6p, reflection)
        h_f = self.mp(db, h_e)
        return self.mp(h_e, self.boxed(h_f, g))


def replay(profile, lines, goal, budget):
    def typed(term, is_program):
        require(isinstance(term, tuple) and bool(term), "malformed syntax")
        tag, *args = term
        kinds = ({"const": "a", "search": "nfpp", "ite": "papp"} if is_program else
                 {"plays": "ia", "top": "", "bot": "", "and": "ff", "or": "ff",
                  "impl": "ff", "box": "nf", "diag": "nf"})
        require(tag in kinds and len(kinds[tag]) == len(args), "syntax sort or arity")
        for kind, value in zip(kinds[tag], args):
            if kind in "pf":
                typed(value, kind == "p")
            elif kind == "a":
                require(value in ("C", "D"), "invalid action")
            elif kind == "i":
                require(type(value) is int and 0 <= value < len(profile), "bad atom index")
            else:
                numeral(value)

    numeral(budget)
    for p in profile:
        typed(p, True)
    typed(goal, False)
    checker = Transcript(profile)
    for line in lines:
        for value in line.args:
            if isinstance(value, tuple):
                typed(value, False)
            else:
                numeral(value)
        checker.emit(line.rule, *line.args, refs=line.refs)
    require(bool(checker.proved), "empty transcript")
    theorem = checker.proved[-1]
    require(theorem.formula == goal and theorem.cost <= budget, "wrong conclusion or budget")
    return theorem.cost


def prove_guard_from(t, antecedent, phi, projections):
    """Derive antecedent -> positive guard by trying its alternatives in syntax order."""
    tag = phi[0]
    if tag == "top":
        return t.emit("implTop", antecedent)
    if tag == "plays":
        return projections.get(phi)
    if tag == "and":
        left = prove_guard_from(t, antecedent, phi[1], projections)
        if left is None:
            return None
        right = prove_guard_from(t, antecedent, phi[2], projections)
        if right is None:
            return None
        return t.emit("andIntroImp", refs=(left, right))
    if tag == "or":
        for j, rule in ((1, "orLeft"), (2, "orRight")):
            inner = prove_guard_from(t, antecedent, phi[j], projections)
            if inner is not None:
                return t.trans(inner, t.emit(rule, phi[1], phi[2]))
    return None


def direct_certificate(profile, phi):
    t = Transcript(profile)
    proj = {atom(i, p[1]): t.emit("constBranch", i, TOP)
            for i, p in enumerate(profile) if p[0] == "const"}
    implication = prove_guard_from(t, TOP, phi, proj)
    if phi == TOP:
        return t, t.emit("topIntro")
    if implication is None:
        return None
    return t, t.mp(implication, t.emit("topIntro"))


def joint_certificate(profile, indices, k):
    """Try a guessed positive support set; every successful answer has an NPf witness."""
    t = Transcript(profile)
    atoms = [atom(i) for i in indices]
    theta = conjunction(atoms)
    fb = k // 2
    ant = box(fb, theta)
    projections = {}
    suffix, path = theta, None
    for a in atoms:
        left = t.emit("andLeft", suffix[1], suffix[2])
        right = t.emit("andRight", suffix[1], suffix[2])
        projections[a] = left if path is None else t.trans(path, left)
        path = right if path is None else t.trans(path, right)
        suffix = suffix[2]
    legs, queries = [], {}
    for i in indices:
        p = profile[i]
        if p == C:
            legs.append(t.emit("constBranch", i, ant))
        elif p[0] == "search" and p[1] == k and p[3:] == (C, D):
            h = prove_guard_from(t, theta, p[2], projections)
            if h is None or t.proved[h].cost + fb + size(p[2], profile) > k:
                return None
            queries[p[2]] = h
            legs.append(t.trans(t.lift(h, fb, k), t.emit("searchBranch", i)))
        else:
            return None
    reflection = t.emit("implTop", ant)
    for leg in reversed(legs):
        reflection = t.emit("andIntroImp", refs=(leg, reflection))
    # These are sufficient concrete budgets; inability to fit is an unknown search result.
    g = 32 * (t.proved[reflection].cost + size(theta, profile) + numeral(k) + 8)
    try:
        joint = t.lob(reflection, g)
    except ValueError as e:
        if str(e) in {"decreasing box", "necessitation exceeds box budget"}:
            return None
        raise
    outputs = {}
    for goal, implication in queries.items():
        line = t.mp(implication, joint)
        if t.proved[line].cost <= k:
            outputs[goal] = line
    return t, outputs
