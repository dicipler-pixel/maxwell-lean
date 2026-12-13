"""Exact checks for the paired observation theorem. Python 3.10+, standard library only."""

from fractions import Fraction as Q
from math import log
from itertools import combinations
from collections import Counter


def P(model, k):
    # At time k*log(2)
    return sum(p * Q(1, 2 ** (k * r)) for r, p in model)


def L(model):
    return sum(p * r for r, p in model)


def S(model, k):
    return sum(p * r * Q(1, 2 ** (k * r)) for r, p in model) / L(model)


def W(model):
    return tuple((Q(1, r), p * r / L(model)) for r, p in model)


A = ((3, Q(7, 75)), (7, Q(68, 75)))
B = ((5, Q(187, 315)), (11, Q(128, 315)))
assert (1 / L(A), 1 / L(B)) == (Q(75, 497), Q(105, 781))
for name, M in [("A", A), ("B", B)]:
    assert sum(p for r, p in M) == 1 and sum(w for tau, w in W(M)) == 1
    m = sum(tau * w for tau, w in W(M))
    assert m == 1 / L(M)
    for k in range(12):
        raw = sum(w * (tau / m - 1) * Q(1, 2 ** (k * int(1 / tau))) for tau, w in W(M))
        assert raw == P(M, k) - S(M, k)
    print(name, "mean", m, "(tau,w)", [(str(tau), str(w)) for tau, w in W(M)])
    print("P,S,R at log 2", P(M, 1), S(M, 1), P(M, 1) - S(M, 1))
    print("P at 2 log 2", P(M, 2))
assert P(A, 1) == P(B, 1) == Q(3, 160)
assert S(A, 1) == S(B, 1) == Q(29, 2272)
assert P(A, 2) > P(B, 2)


# H(z)=P_A-P_B is rational polynomial in z=e^-t.
def H(z):
    return sum(p * z**r for r, p in A) - sum(p * z**r for r, p in B)


assert H(Q(1)) == H(Q(1, 2)) == 0
assert H(Q(1, 2) + Q(1, 10000)) < 0 < H(Q(1) - Q(1, 10000))
left, right = Q(1, 2) + Q(1, 10000), Q(1) - Q(1, 10000)
for _ in range(60):
    mid = (left + right) / 2
    if H(mid) < 0:
        left = mid
    else:
        right = mid
print("interior crossing time approx", -log((left + right) / 2), "of", log(2))


# Independent exhaustive check of small equal-P,S collisions.
def search():
    # All positive rational P weights j/3150 for each ordinal rate pair.
    # index P and lambda and S via unreduced integer sums and reduced rationals.
    db = {}
    collisions = 0
    tested = 0
    for a, b in combinations(range(1, 12), 2):
        for j in range(1, 3150):
            l = 3150 - j
            p = j * 2 ** (11 - a) + l * 2 ** (11 - b)
            s = Q(j * a * 2 ** (11 - a) + l * b * 2 ** (11 - b), j * a + l * b)
            p2 = j * 2 ** (22 - 2 * a) + l * 2 ** (22 - 2 * b)
            key = (p, s)
            rate = Q(j * a + l * b, 3150)
            for oldrate, oldp in db.get(key, []):
                collisions += 1
                assert oldrate != rate and (oldrate - rate) * (oldp - p2) < 0
            db.setdefault(key, []).append((rate, p2))
            tested += 1
    print("rational models", tested, "same P,S pairs", collisions)
    return collisions


assert search() == 1


def exposure(model, i, j):
    # Integral of P between i log 2 and j log 2.
    return sum(p * (Q(1, 2 ** (i * r)) - Q(1, 2 ** (j * r))) / r for r, p in model)


assert [
    label for r, label in sorted([(r, "A") for r, p in A] + [(r, "B") for r, p in B])
] == list("ABAB")
assert exposure(A, 1, 2) > exposure(B, 1, 2)
u, v = P(A, 2) - P(B, 2), P(A, 3) - P(B, 3)
assert u > 0 and v > 0 and u != v


def signed(model):
    return v * P(model, 2) - u * P(model, 3)


assert signed(A) == signed(B)


# A separate, exact rank check of the 2K x 2K confluent map.
# At rate i and time k*log 2, the Jacobian has columns e^(-i*t) and -p*t*e^(-i*t).
# Scale the second by -1/(p log 2), and use a formally transcendental log 2.
# Instead of arithmetic in Q(log 2), test raw jets in rate-space for a rational grid
# of k by substituting log 2 -> 1. This is a generic-rank certificate, not an error bound.
def rank(A):
    n = len(A)
    for j in range(n):
        k = next((i for i in range(j, n) if A[i][j]), None)
        if k is None:
            return j
        A[j], A[k] = A[k], A[j]
        for i in range(j + 1, n):
            c = A[i][j] / A[j][j]
            A[i] = [x - c * y for x, y in zip(A[i], A[j])]
    return n


for K in range(1, 11):
    J = []
    for k in range(K):
        s = [Q(1, 2 ** (k * i)) for i in range(1, K + 1)]
        J += [
            s + [k * z for z in s],
            [-i * z for i, z in enumerate(s, 1)]
            + [(1 - k * i) * z for i, z in enumerate(s, 1)],
        ]
    assert rank(J) == 2 * K
print("exact nonzero determinant polynomial checks K=1..10 passed")
