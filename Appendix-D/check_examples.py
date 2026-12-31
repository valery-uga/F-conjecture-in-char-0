"""Small exact checks for 'An explicit marked rational curve outside the F-cone'.

Run with Python 3.9 or later, with no additional packages. Only the named
finite calculations are checked. This program does not construct the full
marked curve, enumerate its F-curves, or verify the general proof.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Please run this file without the -O or -OO option.")


def subsets(items, minimum=0):
    for n in range(minimum, len(items) + 1):
        for t in combinations(items, n):
            yield frozenset(t)


def field_check():
    p = (1 << 1279) - 1
    s = 4
    for _ in range(1277):
        s = (s * s - 2) % p
    assert s == 0 and gcd(p, 6) == 1 and p > (1 << 816)
    assert p % 3 == 1 and p < 2 * (p - 1)
    print("Section 1. The 1277th residue is zero.")


@dataclass(frozen=True)
class E:
    """a + b*zeta with zeta**2 + zeta + 1 = 0."""
    a: int
    b: int = 0

    def __add__(self, e):
        return E(self.a + e.a, self.b + e.b)

    def __sub__(self, e):
        return E(self.a - e.a, self.b - e.b)

    def __mul__(self, e):
        return E(self.a * e.a - self.b * e.b,
                 self.a * e.b + self.b * e.a - self.b * e.b)

    def norm(self):
        return self.a**2 - self.a * self.b + self.b**2


def det(v, w, x):
    return sum((v[i] * (w[j] * x[k] - w[k] * x[j])
                for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1))), E(0))


def hesse_check():
    """Check the nine affine sections, the four panels and the integral lift."""
    zero, one, zeta = E(0), E(1), E(0, 1)
    roots = [one, zeta, zeta * zeta]
    assert roots[2] * zeta == one
    # Each pair is the slope and the intercept of a section in (3.3).
    points = [(m, zero) for m in [E(-1), E(-4, -6), E(2, 6)]]
    for (m, _), u in zip(points, roots):
        assert m * (one + u) == E(2) * (one - E(2) * u)
    points += [(E(8) * u - E(4), E(2) * u) for u in roots]
    points += [(E(2) - E(8) * u * u, E(-2) * u * u) for u in roots]
    assert len({m for m, _ in points}) == 9
    columns = [(one, zero - u, zero) for u in roots]
    columns += [(zero, one, zero - u) for u in roots]
    columns += [(zero - u, zero, one) for u in roots]
    integral = []
    for (a, b, c), (m, n) in zip(columns, points):
        assert a != b and m * (a - b) == E(2) * (a + E(2) * b + E(4) * c)
        assert n * (a - b) == E(2) * c
        j = len(integral) % 3
        last = [zero, one, one + zeta][j]
        assert last * (one - zeta) == a + b + c
        integral.append((a, b, last))
    v = range(9)
    lines = set()
    for triple in combinations(v, 3):
        determinants = [det(*(X[j] for j in triple)) for X in
                        (columns, integral, [(m, n, one) for m, n in points])]
        assert len({d == zero for d in determinants}) == 1
        if determinants[0] == zero:
            lines.add(frozenset(triple))
        else:
            assert determinants[0].norm() == 3 and determinants[1].norm() == 1
    panels = {(1, 0), (0, 1), (1, 1), (1, -1)}
    drawn = {frozenset(j for j in v if (a * (j // 3) + b * (j % 3)) % 3 == c)
             for a, b in panels for c in range(3)}
    assert lines == drawn and len(lines) == 12
    assert all(sum({i, j} <= line for line in lines) == 1
               for i, j in combinations(v, 2))
    degrees = {s: int(any(frozenset(t) not in lines for t in combinations(s, 3)))
               for s in subsets(v, 3)}
    assert Counter(degrees.values()) == {0: 12, 1: 454}
    num = sum((-1)**(len(s)-3) * 2**len(s) * d for s, d in degrees.items())
    assert num == 32
    # Check Proposition 3.1, including all 466 restrictions.
    terms = []
    for x in v:
        parts = [frozenset(y for y in line if y > x) for line in lines if x in line]
        parts = sorted((s for s in parts if s), key=min)
        for i, block in enumerate(parts[:-1]):
            terms.append((frozenset([x]), block, frozenset().union(*parts[i+1:])))
    for s, d in degrees.items():
        assert sum(s <= a | b | c and bool(s & a) and bool(s & b) and bool(s & c)
                   for a, b, c in terms) == d
    assert sum(all(len(part) % 2 for part in term) for term in terms) == 4
    # Color 0 is inactive. Test the parity argument for every assignment.
    count = 0
    for chi in product(range(4), repeat=9):
        if not all(chi.count(i) % 2 for i in (1, 2, 3)):
            continue
        line_colors = [{chi[j] for j in line} for line in lines]
        if {1, 2, 3} in line_colors:
            continue
        count += 1
        assert 0 in chi and min(chi.count(i) for i in (1, 2, 3)) == 1
        for i, j in combinations((1, 2, 3), 2):
            assert {0, i, j} in line_colors
    print("Sections 2, 3 and 7. All 466 heights, the 12 lines, the integral lift")
    print("  and the F-decomposition on the nine labels agree. Odd weight =", num // 8)
    print("  Odd assignments satisfying the line rule =", count)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def minus(p, q):
    return trim([(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def polynomial_gcd(p, q):
    while q:
        while len(p) >= len(q):
            leading = Q(p[-1]) / q[-1]
            p = minus(p, (0,) * (len(p) - len(q)) + tuple(leading * b for b in q))
        p, q = q, p
    return p


def height(polys):
    ds = [minus(poly, polys[0]) for poly in polys[1:]]
    divisor = ()
    for d in ds:
        divisor = polynomial_gcd(divisor, d)
    return max(map(len, ds)) - len(divisor)


def seven_check():
    # Use the parameters drawn in Figure 3. Label 0 is p_0.
    roots = [0, 1, Q(1, 5), Q(4, 5)]
    edges = list(combinations(range(4), 2))
    polys = [()] + [(roots[i] * roots[j], -roots[i]-roots[j], 1) for i, j in edges]
    all_labels = frozenset(range(7))
    stars = {frozenset([0] + [i + 1 for i, edge in enumerate(edges) if j in edge])
             for j in range(4)}
    assert len(set(polys)) == 7 and len(stars) == 4

    def f(s):
        return max(0, len(s)-4) + int(s in stars)

    def delta(a, b, c):
        return (f(a | b | c) + f(a) + f(b) + f(c)
                - f(a | b) - f(a | c) - f(b | c))

    total = 0
    for s in subsets(all_labels, 4):
        d = height([polys[j] for j in s])
        assert d == 2 - (0 not in s) - sum(s <= star for star in stars)
        coeff = sum((-1)**(len(s)-len(t)) * f(t) for t in subsets(s))
        total += coeff * d
    assert total == 0
    frequency = Counter()
    for chi in product(range(4), repeat=7):
        classes = [frozenset(i for i in all_labels if chi[i] == color)
                   for color in [1, 2, 3]]
        frequency[delta(*classes)] += 1
    assert frequency == {0: 9742, 1: 6192, 2: 450}
    # Edge order is 01, 02, 03, 12, 13, 23, with 2 = lambda and 3 = mu.
    assert delta({0, 1}, {4}, {2, 3, 6}) == 1
    print("Section 4. The seven-label test has integrated value zero.")
    print("  Distribution on 4^7 assignments =", dict(sorted(frequency.items())))


def check_charts():
    for t in map(Q, range(-10, 11)):
        x, y, z = t + 1, Q(0), 2 * t
        p = x - (y-x) * (z-x)
        tau = (t+1) / 2
        assert p == t * (t+1) == 2 * t * tau
        if t:
            assert 2 * t * tau / (2*tau-1) == x
        if t not in (-1, 1):
            assert 1 / (p-x) == (1 / (y-x) + 1 / (z-x)) / 2
    # Cross-ratios and the kernel directions in the four-pattern argument.
    for r, offset in product((Q(j, 10) for j in range(9, 19)), (Q(0), Q(1, 13))):
        w, u, v, b = (Q(2)+offset, -2-offset/r**2, -1-r*offset, Q(5)+offset/r)
        y = w + r**2*u
        z = w + v/r
        x = y + z - w + r*b
        p = w-u*v/b
        assert y == 2-2*r**2 and z == 2-1/r and x == y+z-2+5*r
        assert (x-y)*(p-z)*r**3*u == (x-z)*(p-y)*v
    print("Sections 5 and 6. The worked chart and sampled quartet identities agree.")


def check_bounds():
    q, e, gamma, d = 2**816, Q(1, 2**900), Q(1, 2**24), Q(1, 2**20)
    eta, theta, h = d**2, d**3, d**4
    assert (1+432*32)*Q(1, 2**30) < 1
    assert q >= 2**16 / h**10
    assert 128 / (q*h**4) <= h**2/8 and 4 / (q*h**4) <= h**6/1024
    bad = 2**15 * e / h**9
    six = (144*d + 2*eta/(3*d) + 4*theta/(3*eta)
           + 64*theta + 4*theta/3 + 8*h/(3*eta) + bad)
    assert six <= 147*d + bad
    regular = 3024*(147*d + bad) + 9*e
    poles = 432*(198*gamma + 2/(q*gamma))
    assert regular < Q("0.423934937") and poles < Q("0.005098343")
    assert regular + poles < Q(43, 100) < 3
    print("Sections 7 to 9. Rational comparison of the two terms gives a sum < 0.43.")


if __name__ == "__main__":
    field_check()
    hesse_check()
    seven_check()
    check_charts()
    check_bounds()
    print("All small checks passed.")
