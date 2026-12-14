"""Exact checks with rational times. All exponentials at positive times are distinct unless rates coincide."""

import sympy as s
from collections import defaultdict

Q = s.Rational
A = [(1, Q(1, 2)), (3, Q(1, 2))]
B = [(1, Q(1, 3)), (2, Q(1, 2)), (4, Q(1, 6))]
C = [(1, Q(3, 4)), (3, Q(1, 4))]
D = [(1, Q(7, 12)), (Q(7, 4), Q(1, 15)), (3, Q(7, 20))]


def audit(p):
    assert all(t > 0 and w > 0 for t, w in p) and sum(w for t, w in p) == 1
    m = sum(t * w for t, w in p)
    a = defaultdict(lambda: s.Integer(0))
    for t, w in p:
        a[t] += w * (t - m) / m
    area = sum(t * v for t, v in a.items())
    assert sum(a.values()) == 0 and area == sum(w * (t - m) ** 2 for t, w in p) / m
    return m, {t: v for t, v in a.items() if v}, area


def response(a, t):
    return sum(v * s.exp(-t / s.Integer(u)) for u, v in a.items())


def R(p, t):
    return response(audit(p)[1], t)


for n, p in zip("ABCD", [A, B, C, D]):
    print(n, audit(p), "R1", R(p, 1).evalf(20))
assert audit(A)[1:] == audit(C)[1:] == audit(D)[1:]
assert audit(A)[2] == audit(B)[2] and audit(A)[1] != audit(B)[1]
u, m = s.symbols("u m", positive=True)


def translated(p):
    return sum(v * u ** (12 // t) for t, v in audit(p)[1].items())


poly = s.expand(12 * (translated(A) - translated(B)))
assert poly == s.expand(u**3 * (-(u**9) + 3 * u - 2))
h = s.cancel(poly / u**3 / (1 - u))
print("polynomial, ratio", s.factor(poly), h)
assert h == sum(u**j for j in range(1, 9)) - 2
print("isolating intervals", s.intervals(h, eps=Q(1, 10**21)))
[(ab, mult)] = [(x, y) for x, y in s.intervals(h, eps=Q(1, 10**21)) if x[0] > 0]
assert mult == 1 and ab[1] < Q(9, 10) < Q(11, 12)
print(
    "time bounds [-12 ln(b), -12 ln(a)]",
    *[(-12 * s.log(t)).evalf(22) for t in ab[::-1]],
)
F = sum(v * m / (t - m) for t, v in audit(A)[1].items())
print("excess", s.factor(F - 1))
assert set(s.solve(F - 1, m)) == {Q(3, 2), s.Integer(2)}
# Independent channel, applied to all layers. Normalized short-time slope of recovery and first inverse moment.
for p in [A, B, C, D]:
    mean, a, area = audit(p)
    H = sum(w / t for t, w in p)
    slope = -sum(v / t for t, v in a.items())
    assert H - slope == 1 / mean
    print("H", H, "slope", slope, "inferred m", 1 / (H - slope))
# A second readout S(t)=sum w exp(-t/tau) under an additional preparation assumption.
for p in [A, B, C, D]:
    mean, a, _ = audit(p)
    for t in [0, 1, 3]:
        S = sum(w * s.exp(-s.Rational(t) / q) for q, w in p)
        I = sum(w * q * s.exp(-s.Rational(t) / q) for q, w in p)
        assert s.simplify(I - mean * (R(p, t) + S)) == 0
# An ordinary, uncentered second trace at just one positive time resolves the m aliases for this example?
for p in [A, C, D]:
    print("S(1)", sum(w * s.exp(-1 / s.Rational(t)) for t, w in p).evalf(18))
