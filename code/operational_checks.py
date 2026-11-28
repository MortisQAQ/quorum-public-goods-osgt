"""Operational evidence using positive certificates and sound negative decisions.

No graph or collapse operator is an input to Execution. Enumerating all joint
action assignments produces an outer approximation. Multiple remaining assignments
are reported as unresolved, never treated as failed proof searches.
"""

from collections import Counter
from itertools import combinations

from bounded_search import BoundedSearch
from npf_certificates import (BOT, C, D, TOP, atom, box, direct_certificate, imp,
                              joint_certificate, replay, require, size)


def short_queries(profile, k):
    """All derivable formulae at k <= 4 by rule exhaustion.

    A binary-premise rule costs at least 5, as do projections/injections, modal
    implications, diagonals and searchBranch. Positive cost rules leave exactly
    topIntro, implTop, constBranch, and boxIntro at 1 on top. The antecedents of
    implTop and constBranch must have size at most 2.
    """
    require(0 <= k <= 4, "short-query bound")
    small = [TOP, BOT] + [atom(i, a) for i in range(len(profile)) for a in ("C", "D")
                         if size(atom(i, a), profile) <= 2]
    axioms = [TOP] + [imp(f, TOP) for f in small]
    axioms += [imp(f, atom(i, p[1])) for i, p in enumerate(profile) if p[0] == "const"
               for f in small]
    result = {phi for phi in axioms if size(phi, profile) <= k}
    if k == 4:
        result.add(box(1, TOP))
    return result


def formula_truth(phi, mask):
    tag = phi[0]
    if tag == "top":
        return True
    if tag == "bot":
        return False
    if tag == "plays":
        return bool(mask & (1 << phi[1])) == (phi[2] == "C")
    if tag in ("and", "or", "impl"):
        left, right = formula_truth(phi[1], mask), formula_truth(phi[2], mask)
        if tag == "and":
            return False if False in (left, right) else True if left is right is True else None
        if tag == "or":
            return True if True in (left, right) else False if left is right is False else None
        return True if left is False or right is True else False if left is True and right is False else None
    # Modal subformulas can have computational content not decided by action bits.
    return None


def queries(p):
    if p[0] == "const":
        return set()
    if p[0] == "search":
        return {(p[1], p[2])} | queries(p[3]) | queries(p[4])
    return queries(p[1]) | queries(p[3]) | queries(p[4])


def height(p):
    if p[0] == "const":
        return 1
    sub = p[3:5] if p[0] == "search" else (p[1], p[3], p[4])
    return 1 + max(map(height, sub))


class Execution:
    def __init__(self, profile):
        self.profile = profile
        self.small_search = BoundedSearch(profile)
        self.evidence = {}
        self.reasons = Counter()
        needed = set().union(*(queries(p) for p in profile))
        for k, phi in sorted(needed):
            if k <= 10 or size(phi, profile) > k:
                continue
            found = direct_certificate(profile, phi)
            if found is not None:
                self.accept(k, phi, *found)
        for k in sorted({k for k, _ in needed if k > 10}):
            missing = {phi for budget, phi in needed if budget == k and
                       size(phi, profile) <= k and (k, phi) not in self.evidence}
            indices = [i for i, p in enumerate(profile)
                       if p == C or (p[0] == "search" and p[1] == k and p[3:] == (C, D))]
            for count in range(len(indices), 0, -1):
                for guess in combinations(indices, count):
                    if not missing:
                        break
                    # Enumerate and try supports directly against program source, never peel a graph.
                    if not any(queries(profile[i]) & {(k, phi) for phi in missing} for i in guess):
                        continue
                    found = joint_certificate(profile, guess, k)
                    if found is None:
                        continue
                    t, goals = found
                    for phi in missing.intersection(goals):
                        if self.accept(k, phi, t, goals[phi]):
                            missing.remove(phi)
        self.masks = [mask for mask in range(1 << len(profile))
                      if all(("C" if mask >> i & 1 else "D") in self.run(p, height(p), mask)
                             for i, p in enumerate(profile))]
        require(bool(self.masks), "no possible outcome: certificate or semantics mismatch")

    def accept(self, k, phi, t, line):
        if t.proved[line].cost > k:
            return False
        # Replay from primitive instructions without trusting the builder's assigned costs.
        lines = t.lines[:line + 1]
        cost = replay(self.profile, lines, phi, k)
        self.evidence[(k, phi)] = (cost, lines)
        return True

    def answers(self, k, phi, mask):
        if (k, phi) in self.evidence:
            self.reasons["replayed NPf certificate"] += 1
            return (True,)
        if k <= 10:
            self.reasons["exhaustive budgets 0..10"] += 1
            return (self.small_search.decide(k, phi),)
        if size(phi, self.profile) > k:
            self.reasons["conclusion exceeds budget"] += 1
            return (False,)
        if formula_truth(phi, mask) is False:
            self.reasons["soundness in hypothetical outcome"] += 1
            return (False,)
        self.reasons["unresolved branch explored both ways"] += 1
        return (False, True)

    def run(self, p, fuel, mask):
        if fuel == 0:
            return {None}
        if p[0] == "const":
            return {p[1]}
        if p[0] == "search":
            yes_no = self.answers(p[1], p[2], mask)
        else:
            test = self.run(p[1], fuel - 1, mask)
            outcomes = {None} if None in test else set()
            for actual in test - {None}:
                outcomes.update(self.run(p[3] if actual == p[2] else p[4], fuel - 1, mask))
            return outcomes
        return set().union(*(self.run(p[3] if yes else p[4], fuel - 1, mask) for yes in yes_no))

    @property
    def exact(self):
        require(len(self.masks) == 1, f"unresolved outcomes {self.masks}")
        return self.masks[0]
