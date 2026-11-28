"""Exhaustive backward decision procedure for small NPf budgets.

Every recursive proof premise has a strictly lower available budget (the
conclusion costs at least one). A binary rule's unmentioned middle formula
occurs in a premise and is enumerated by exact formula size. An unmentioned
diagonal gate's budget numeral occurs in its paid premise. These two bounds
make the search finite without guessing which formulas might be relevant.
The exponential finite-alphabet enumeration is intended for small examples.
"""

from functools import cache

from npf_certificates import BOT, TOP, atom, box, imp, require, size


def numerals_of_size(length):
    if length == 1:
        return range(2)
    return range(1 << (length - 1), 1 << length)


class BoundedSearch:
    def __init__(self, profile):
        self.profile = profile
        # Each run's caches belong to its profile, so discarded profiles can be collected.
        self.terms_of_size = cache(self.terms_of_size)
        self.proves = cache(self.proves)

    def terms_of_size(self, length):
        if length < 1:
            return ()
        terms = [TOP, BOT] if length == 1 else []
        for i in range(len(self.profile)):
            if size(atom(i), self.profile) == length:
                terms.extend((atom(i), atom(i, "D")))
        for a in range(1, length - 1):
            b = length - 1 - a
            terms.extend((tag, x, y) for x in self.terms_of_size(a)
                         for y in self.terms_of_size(b) for tag in ("and", "or", "impl"))
            terms.extend((tag, n, x) for x in self.terms_of_size(b)
                         for n in numerals_of_size(a) for tag in ("box", "diag"))
        return tuple(terms)

    def pair(self, available, left, right):
        low = size(left, self.profile)
        high = available - size(right, self.profile)
        return any(self.proves(a, left) and self.proves(available - a, right)
                   for a in range(low, high + 1))

    def gated(self, available, phi):
        # size(imp(box(fb,phi),phi)) = numCost(fb) + 2*size(phi) + 2
        max_digits = available - 2 * size(phi, self.profile) - 2
        return any(self.proves(available, imp(box(fb, phi), phi))
                   for digits in range(1, max_digits + 1) for fb in numerals_of_size(digits))

    def implies_by_axiom(self, x, y):
        if y == TOP:
            return True
        if x[0] == "and" and y in x[1:]:
            return True
        if y[0] == "or" and x in y[1:]:
            return True
        if y[0] == "plays":
            p = self.profile[y[1]]
            if p == ("const", y[2]):
                return True
            if (p[0] == "search" and p[3] == ("const", y[2]) and p[4][0] == "const"
                    and x == box(p[1], p[2])):
                return True
        if x[0] == "box":
            a, body = x[1:]
            if y[0] == "box":
                b, inner = y[1:]
                if (inner == body and a <= b) or (inner == x and a + size(x, self.profile) <= b):
                    return True
            if (body[0] == "impl" and y[0] == "impl"
                    and y[1][0] == "box" and y[2][0] == "box"):
                b, source = y[1][1:]
                c, target = y[2][1:]
                if body == imp(source, target) and a + b + size(target, self.profile) <= c:
                    return True
        return False

    def proves(self, budget, goal):
        available = budget - size(goal, self.profile)
        if available < 0:
            return False
        if goal == TOP:
            return True
        if goal[0] == "box" and goal[1] <= available and self.proves(goal[1], goal[2]):
            return True
        if goal[0] == "impl":
            x, y = goal[1:]
            if self.implies_by_axiom(x, y):
                return True
            if y[0] == "and" and self.pair(available, imp(x, y[1]), imp(x, y[2])):
                return True
            for diag, expansion in ((x,y), (y,x)):
                if diag[0] == "diag" and expansion == imp(box(diag[1], diag), diag[2]):
                    if self.gated(available, diag[2]):
                        return True
            bound = (available - size(x, self.profile) - size(y, self.profile) - 2) // 2
            for length in range(1, bound + 1):
                for middle in self.terms_of_size(length):
                    if self.pair(available, imp(x, middle), imp(middle, y)):
                        return True
                    # impS2 duplicates x in the premises; the preceding bound is conservative.
                    if self.pair(available, imp(x, imp(middle, y)), imp(x, middle)):
                        return True
        # MP needs imp(middle,goal) and middle, both paid inside 'available'.
        bound = (available - size(goal, self.profile) - 1) // 2
        for length in range(1, bound + 1):
            for middle in self.terms_of_size(length):
                if self.pair(available, imp(middle, goal), middle):
                    return True
        return False

    def decide(self, k, goal):
        require(0 <= k <= 10, "executable exhaustive-search limit is 10")
        return self.proves(k, goal)
