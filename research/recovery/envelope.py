"""Stress tests of the bound and second preparation, independent of optics."""

import numpy as np
import sympy as s
import itertools
from fractions import Fraction as F
from math import exp, sqrt

# Open Math independent example
for m in [F(8), F(9), F(21, 2)]:
    x = m / 10 / (m - 7)
    y = m / 10 / (12 - m)
    z = 1 - x - y
    assert z >= 0 and 7 * x + m * z + 12 * y == m
    assert (7 / m - 1) * x == -F(1, 10) and (12 / m - 1) * y == F(1, 10)
    print("OM weights", m, x, z, y)
a, b, m, t = s.symbols("a b m t", positive=True)
C = (s.sqrt(b) - s.sqrt(a)) / (s.sqrt(b) + s.sqrt(a))
D = (m - a) * (b - m) / m / (b - a)
assert s.simplify(C - D - (m - s.sqrt(a * b)) ** 2 / (m * (b - a))) == 0
assert s.simplify(2 * C / (1 + C**2) - (b - a) / (b + a)) == 0
assert s.simplify(D - D.subs(m, a * b / m)) == 0
rng = np.random.default_rng(20261213)
trials = 0
peak = 0
gerr = 0
maxratio = 0
for k in [2, 3, 4, 8, 16]:
    for block in range(10):
        x = np.exp(rng.uniform(-2, 2, (20000, k)))
        w = rng.exponential(1, x.shape)
        w /= w.sum(axis=1, keepdims=True)
        m = (w * x).sum(1)
        lo = x.min(1)
        hi = x.max(1)
        u = np.exp(rng.uniform(-3, 3, len(x)))
        E = np.exp(-u[:, None] / x)
        S = (w * E).sum(1)
        R = (w * (x / m[:, None] - 1) * E).sum(1)
        # more stable time range near endpoints
        bound = ((np.sqrt(hi) - np.sqrt(lo)) / (np.sqrt(hi) + np.sqrt(lo))) * (
            np.exp(-u / hi) - np.exp(-u / lo)
        )
        assert np.all(R >= -1e-13) and np.all(R <= bound + 1e-13)
        mask = bound > 1e-7
        peak = max(peak, np.max(R[mask] / bound[mask]))
        A = (w * x * (-np.expm1(-u[:, None] / x))).sum(1)
        diff = abs(A - m * (1 - S - R))
        gerr = max(gerr, diff.max())
        assert diff.max() < 3e-14
        tests = 1e-4
        for dR, dS, dJ in itertools.product([-tests, tests], repeat=3):
            den = 1 - R - S
            valid = den > 2 * tests
            measured = (A + u * dJ) / (den - dR - dS)
            lim = (u * tests + 2 * tests * m) / (den - 2 * tests)
            assert np.all(abs(measured[valid] - m[valid]) <= lim[valid] + 1e-10)
            maxratio = max(maxratio, (abs(measured - m) / lim)[valid].max())
        trials += len(x)
print(
    "mixtures",
    trials,
    "max fraction of envelope",
    peak,
    "max area residual",
    gerr,
    "error vertices",
    trials * 8,
    "worst ratio to error bound",
    maxratio,
)
for p in [3, 3 + 2 * sqrt(2), 10, 100]:
    c = (sqrt(p) - 1) / (sqrt(p) + 1)
    t = p * np.log(p) / (p - 1)
    print("p,C,tpeak/a,peak", p, c, t, c * (exp(-t / p) - exp(-t)))
# Sharp stability in converging pairs, with a near-invisible third layer at m+eps.
for eps in [1e-1, 1e-2, 1e-3, 1e-4]:
    # mean=2 and equal central contributions at 2+eps, 2-eps
    t = np.linspace(0, 20, 20001)
    delta = eps / 8 * (np.exp(-t / (2 + eps)) - np.exp(-t / (2 - eps)))
    print(
        "epsilon", eps, "peak R change splitting half-weight central mass", delta.max()
    )
