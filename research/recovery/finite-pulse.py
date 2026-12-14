"""Rectangular common current, normalized at switch-off. Ideal linear finite layer model only."""

import csv, numpy as np
from scipy.integrate import quad

xs = {
    "A": [(1, 0.5), (3, 0.5)],
    "C": [(1, 0.75), (3, 0.25)],
    "D": [(1, 7 / 12), (1.75, 1 / 15), (3, 7 / 20)],
}
with open("pulse.csv", "w") as f:
    z = csv.writer(f)
    z.writerow(
        [
            "stack",
            "duration",
            "gate",
            "mean",
            "naive_mean",
            "sliding_mean",
            "residual_if_ideal_short",
            "adjusted_zero_residual",
            "tail_bound",
        ]
    )
    for key, p in xs.items():
        x, w = np.array(p).T
        m = w @ x
        P = lambda t: (x * w) @ np.exp(-t / x) / m
        S = lambda t: w @ np.exp(-t / x)
        for d in [0.001, 0.01, 0.1, 0.5, 1, 2]:
            g = -np.expm1(-d / x) * x / d
            c = w @ g

            def Sd(t):
                return (w * g) @ np.exp(-t / x) / c

            assert abs(Sd(0) - 1) < 1e-14
            for T in [0.1, 0.5, 1, 2, 4, 8]:
                assert abs(Sd(T) - (P(T) - P(T + d)) / (1 - P(d))) < 1e-12
                I = quad(Sd, 0, T)[0]
                lhs = (1 - P(d)) * I
                rhs = quad(P, 0, d)[0] - quad(P, T, T + d)[0]
                assert abs(lhs - rhs) < 1e-13
                Rd = (x * w / m * np.exp(-d / x) - P(d) * w * g / c) @ np.exp(-T / x)
                assert abs(P(T + d) - P(d) * Sd(T) - Rd) < 1e-13
                # Measure the pulse-end voltage relative to ideal Q/C. This gain c resolves m.
                correct = d * c / (1 - P(d))
                assert abs(correct - m) < 1e-11
                z.writerow(
                    [
                        key,
                        d,
                        T,
                        m,
                        I / (1 - P(T)),
                        correct,
                        P(T) - (P(T) - S(T)) - Sd(T),
                        P(T + d) - P(d) * Sd(T) - Rd,
                        np.exp(-T / max(x)),
                    ]
                )
