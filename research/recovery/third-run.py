"""Extra ideal control, arbitrary common time. Approximate gates, timing error and a miscalibrated preparation."""

import numpy as np, csv

stacks = {
    "A": ([1, 3], [1 / 2, 1 / 2]),
    "B": ([1, 2, 4], [1 / 3, 1 / 2, 1 / 6]),
    "C": ([1, 3], [3 / 4, 1 / 4]),
    "D": ([1, 7 / 4, 3], [7 / 12, 1 / 15, 7 / 20]),
}
with open("three-runs.csv", "w") as f:
    w = csv.writer(f)
    w.writerow(
        [
            "model",
            "T",
            "P",
            "S",
            "R",
            "I",
            "m",
            "via_P",
            "via_S_and_R",
            "gate_32",
            "time_skew_1pct",
            "S_gain_1pct",
            "P_gain_1pct",
        ]
    )
    for k, (x, y) in stacks.items():
        x = np.array(x)
        y = np.array(y)
        m = x @ y
        S = lambda t: np.exp(-np.asarray(t)[..., None] / x) @ y
        for t in [0.01, 0.1, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
            E = np.exp(-t / x)
            P = E @ (y * x / m)
            R = E @ (y * (x / m - 1))
            I = (-np.expm1(-t / x)) @ (x * y)
            s = S(t)
            assert abs(P - R - s) < 5e-15
            assert abs(I / (1 - P) - m) < 1e-12
            assert abs(I / (1 - s - R) - m) < 1e-12
            trap = np.trapezoid(S(np.linspace(0, t, 33)), dx=t / 32)
            assert abs(trap - I) <= t * (t / 32) ** 2 / (12 * min(x) ** 2) + 1e-14
            Iskew = (-np.expm1(-t * 1.01 / x)) @ (x * y)
            w.writerow(
                [
                    k,
                    t,
                    P,
                    s,
                    R,
                    I,
                    m,
                    I / (1 - P),
                    I / (1 - s - R),
                    trap / (1 - P),
                    Iskew / (1 - P),
                    1.01 * I / (1 - P),
                    I / (1 - 1.01 * P),
                ]
            )
