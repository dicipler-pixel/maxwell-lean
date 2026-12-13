import sympy as s
from math import lcm


def construct(n):
    # exactly n positive R samples and S only at the final sample
    N = n + 3
    t = s.Matrix([s.Rational(1, j) for j in range(1, N + 1)])
    w = s.ones(N, 1) / N
    m = t.dot(w)

    def row(k):
        return s.Matrix([2 ** (-s.Integer(k) * j) for j in range(1, N + 1)]).T

    def M(u):
        return s.Matrix.vstack(
            s.ones(1, N),
            t.T,
            *[row(k) * (s.diag(*t) / u - s.eye(N)) for k in range(1, n + 1)],
            row(n),
        )

    y = M(m) * w
    assert M(m).det() != 0
    for i in range(1, 100):
        u = m + s.Rational(1, 10**i)
        if M(u).det() == 0:
            continue
        b = y.copy()
        b[1] = u
        v = M(u).inv() * b
        if min(v) > 0:
            break
    assert min(v) > 0 and t.dot(v) == u and m != u and M(u) * v == b
    diff = (
        row(n + 1) * (s.diag(*t) / m - s.eye(N)) * w
        - row(n + 1) * (s.diag(*t) / u - s.eye(N)) * v
    )[0]
    assert diff != 0
    print(
        "n",
        n,
        "m",
        m,
        "u−m",
        u - m,
        "min weight",
        float(min(v)),
        "difference at next time",
        float(diff),
    )
    if n <= 3:
        print("weights", list(w), list(v), "data", list(y[2:]), "next difference", diff)


for n in [1, 2, 3, 5, 8, 10, 12]:
    construct(n)
