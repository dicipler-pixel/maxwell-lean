import numpy as np, csv, time, os
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

threadpool_limits(limits=1)


def observations(tau, m, T):
    t = np.arange(1, 17)[:, None] * T / 16
    s = np.exp(-t / tau)
    r = s * (tau / m - 1)
    gate = tau * (-np.expm1(-T / tau)) / T
    return {
        "history": r,
        "history+S": np.vstack([r, s[-1]]),
        "endpoints": np.vstack([r[-1], s[-1]]),
        "gate": np.vstack([r[-1], s[-1], gate]),
    }


def solve(M, y, tau, m):
    k = len(y)
    A = np.column_stack([np.vstack([M, -M]), -np.ones(2 * k)])
    b = np.r_[y, -y]
    C = np.vstack([np.r_[np.ones(len(tau)), 0], np.r_[tau, 0]])
    ans = linprog(
        np.r_[np.zeros(len(tau)), 1],
        A,
        b,
        C,
        [1, m],
        bounds=(0, None),
        method="highs",
        options={
            "dual_feasibility_tolerance": 1e-9,
            "primal_feasibility_tolerance": 1e-9,
            "ipm_optimality_tolerance": 1e-10,
        },
    )
    if not ans.success:
        return [ans.status, np.nan, np.nan, np.nan]
    w = ans.x[:-1]
    e = max(abs(M @ w - y))
    chk = max(abs(w.sum() - 1), abs(w @ tau - m), max(0, -w.min()))
    return [0, ans.fun, e, chk]


if __name__ == "__main__":
    t0 = time.monotonic()
    tau = np.linspace(1, 4, 121)
    with open("profile.csv", "w") as f:
        w = csv.writer(f)
        w.writerow(["T", "mode", "m", "status", "opt", "actual", "constraint_error"])
        for T in [1, 2, 4, 8]:
            obs = {
                k: z.mean(1)
                for k, z in observations(np.array([1.0, 3.0]), 2, T).items()
            }
            for i in range(1300, 2301):
                m = i / 1000
                for k, v in observations(tau, m, T).items():
                    w.writerow([T, k, m, *solve(v, obs[k], tau, m)])
                if i % 100 == 0:
                    print(T, i, round(time.monotonic() - t0, 1), flush=True)
                    f.flush()
