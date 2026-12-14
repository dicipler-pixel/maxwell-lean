import pandas as pd, numpy as np

d = pd.read_csv("profile.csv")
print(
    "status",
    d.status.value_counts(),
    "errors",
    d.constraint_error.max(),
    abs(d.actual - d.opt).max(),
)
assert len(d) == 16016
print(d[d.status != 0].head())
assert d.status.eq(0).all()
rows = []
for (T, k), x in d.groupby(["T", "mode"]):
    for tol in [1e-7, 1e-4, 0.001, 0.01]:
        a = x[x.actual <= tol].m
        c = np.split(a.to_numpy(), np.where(np.diff(a) > 0.00101)[0] + 1)
        rows.append(
            [
                T,
                k,
                tol,
                len(a),
                min(a),
                max(a),
                len(c),
                " | ".join("%g to %g" % (z.min(), z.max()) for z in c),
            ]
        )
res = pd.DataFrame(
    rows,
    columns=["T", "readings", "tol", "candidates", "lo", "hi", "runs", "intervals"],
)
res.to_csv("grid.csv", index=False)
print(res[res.tol == 0.001].to_string(index=False))
