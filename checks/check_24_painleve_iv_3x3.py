"""Checks for Chapter 19 (folder 24-painleve-iv-3x3): the 3x3 Painleve IV parametrix.

Part A (sympy): cyclic relation, Z_3 and Schwarz symmetries of the jumps, Lax pair,
reduction to Painleve IV with (alpha, beta) = (0, -2/9).
Part B (numpy, skipped if numpy is missing): the model problem is solved numerically by
collocation on the six rays, and the structure of the first coefficient, the first-order
system and the Painleve IV equation are tested on the result.
"""

import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 30


def jumps(s1, s2, s3, s4):
    """J_1,...,J_6 on the rays arg(zeta) = pi/6 + (k-1) pi/3, all outward."""
    return [
        sp.Matrix([[1, 0, 0], [s1, 1, s3], [0, 0, 1]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [s2, s4, 1]]),
        sp.Matrix([[1, s3, s1], [0, 1, 0], [0, 0, 1]]),
        sp.Matrix([[1, 0, 0], [s4, 1, s2], [0, 0, 1]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [s3, s1, 1]]),
        sp.Matrix([[1, s2, s4], [0, 1, 0], [0, 0, 1]]),
    ]


def check_algebra():
    s1, s2, s3, s4 = sp.symbols("s1 s2 s3 s4")
    J = jumps(s1, s2, s3, s4)

    # product = I  <=>  g1 = g2 = 0 (same ideal)
    prod = sp.eye(3)
    for m in J:
        prod = prod * m
    entries = [sp.expand(e) for e in (prod - sp.eye(3)) if sp.expand(e) != 0]
    g1 = s4 + s1 + s2 * s3
    g2 = s1 * s2 * s3 + s1**2 + s2 + s3
    G = sp.groebner(entries, s4, s1, s2, s3, order="grevlex")
    H = sp.groebner([g1, g2], s4, s1, s2, s3, order="grevlex")
    assert all(H.contains(e) for e in entries)
    assert G.contains(g1) and G.contains(g2)

    # Z_3 symmetry: rotation by 2 pi/3 shifts k by 2
    A = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    B = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    for k in range(6):
        assert A * J[(k + 2) % 6] * A.inv() == J[k]
    # reflection zeta -> conj(zeta) exchanges ray k and ray 7-k and reverses orientation of sides
    c1, c3 = sp.symbols("c1 c3")  # conjugates of s1, s3
    real = {s2: -c1, s4: -c3}
    conj = {s1: c1, s3: c3, c1: s1, c3: s3}
    for k in range(6):
        Jc = J[5 - k].subs(real).subs(conj, simultaneous=True)
        lhs = (B * Jc * B).inv()
        assert (lhs - J[k].subs(real)).applyfunc(sp.simplify) == sp.zeros(3)
    # with s2 = -conj(s1), s4 = -conj(s3): g1 = 0 gives s3, and then g2 = 0
    sol = (c1 - s1**2) / (1 - s1 * c1)
    solc = (s1 - c1**2) / (1 - s1 * c1)
    sub = {s2: -c1, s3: sol, s4: -solc}
    assert sp.simplify(g1.subs(sub)) == 0 and sp.simplify(g2.subs(sub)) == 0
    print("[ok] cyclic relation, Z_3 and Schwarz symmetries, real slice")


def check_lax():
    y, z = sp.symbols("y zeta")
    w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
    f1, f2 = (sp.Function(n)(y) for n in ("phi1", "phi2"))
    L = sp.diag(w, w**2, 1)
    L2 = sp.diag(w**2, w, 1)
    M = sp.Matrix([[0, w**2 * f1, w**2 * f2], [w * f2, 0, w * f1], [f1, f2, 0]])
    com = lambda a, b: a * b - b * a
    A0 = 3 * y * L + sp.Rational(27, 2) * com(M, L2)
    A1 = sp.Rational(27, 2) * L2
    B0, B1 = 3 * com(M, L), 3 * L
    ode = {
        sp.diff(f1, y): 9 * f2**2 + 2 * sp.I / sp.sqrt(3) * y * f1,
        sp.diff(f2, y): 9 * f1**2 - 2 * sp.I / sp.sqrt(3) * y * f2,
    }
    ZC = sp.diff(A0, y) - B1 + com(A0 + z * A1, B0 + z * B1)
    ZC = ZC.applyfunc(lambda e: sp.simplify(sp.expand(e.subs(ode))))
    assert ZC == sp.zeros(3), ZC

    # Painleve IV
    D = lambda e: sp.expand(sp.diff(e, y).subs(ode))
    P = 3 * sp.sqrt(3) * sp.I * (f2 - f1) - 2 * y / 3
    P1 = D(P)
    P2 = D(P1)
    res = P * P2 - P1**2 / 2 - sp.Rational(3, 2) * P**4 - 4 * y * P**3 - 2 * y**2 * P**2 + sp.Rational(2, 9)
    assert sp.simplify(sp.expand(res)) == 0
    # recovery of phi1 + phi2
    assert sp.simplify(sp.expand(P1 + sp.Rational(2, 3) + 9 * P * (f1 + f2))) == 0
    # rational solution phi1 = phi2 = 0 <-> P = -2y/3
    print("[ok] zero curvature, first-order system, P_IV with (alpha, beta) = (0, -2/9)")


def check_critical_points():
    w = mp.e ** (2j * mp.pi / 3)
    L = [w, w**2, mp.mpf(1)]
    y = mp.mpf("1.7")
    pts = []
    for i, j in ((0, 1), (1, 2), (2, 0)):
        pts.append(-3 * y * (L[i] - L[j]) / (mp.mpf(27) / 2 * (L[i] ** 2 - L[j] ** 2)))
    for p in pts:
        assert min(abs(p - 2 * y / 9 * w**k) for k in range(3)) < mp.mpf(10) ** (-25)
    # decay of the off-diagonal entries on their rays
    pattern = {1: [(1, 0), (1, 2)], 2: [(2, 0), (2, 1)], 3: [(0, 1), (0, 2)],
               4: [(1, 0), (1, 2)], 5: [(2, 0), (2, 1)], 6: [(0, 1), (0, 2)]}
    for k, ents in pattern.items():
        d = mp.e ** (1j * mp.pi * (2 * k - 1) / 6)
        for i, j in ents:
            assert mp.re(d**2 * (L[i] ** 2 - L[j] ** 2)) < -1.4
    print("[ok] critical points of the phase, decay of the jumps")


def numeric_part():
    try:
        import numpy as np
    except ImportError:
        print("[skip] numpy not installed: numerical solution of the model problem not run")
        return
    w = np.exp(2j * np.pi / 3)
    jd, j2 = np.array([w, w**2, 1]), np.array([w**2, w, 1])

    def Q_on(N, x):
        Q = np.zeros((N, len(x)))
        Q[0] = 0.5 * np.log((1 + x) / (1 - x))
        Q[1] = x * Q[0] - 1
        for n in range(1, N - 1):
            Q[n + 1] = ((2 * n + 1) * x * Q[n] - n * Q[n - 1]) / (n + 1)
        return Q

    def Q_off(N, z):
        r, R = np.zeros(len(z), complex), np.zeros((N, len(z)), complex)
        for n in range(N + 400, 0, -1):
            r = n / ((2 * n + 1) * z - (n + 1) * r)
            if n < N:
                R[n] = r
        out = np.zeros((N, len(z)), complex)
        out[0] = 0.5 * (np.log(z + 1) - np.log(z - 1))
        for n in range(1, N):
            out[n] = out[n - 1] * R[n]
        return out

    def first_row_data(y, s1, N=42, L=3.2):
        s3 = (np.conj(s1) - s1**2) / (1 - abs(s1) ** 2)
        v = [np.array(m.tolist(), dtype=complex) for m in jumps(s1, -np.conj(s1), s3, -np.conj(s3))]
        x, wt = np.polynomial.legendre.leggauss(N)
        P = np.array([np.polynomial.legendre.Legendre.basis(n)(x) for n in range(N)])
        T = ((2 * np.arange(N) + 1) / 2)[:, None] * P * wt
        d = [np.exp(1j * (np.pi / 6 + k * np.pi / 3)) for k in range(6)]
        pts = [dk * L * (1 + x) / 2 for dk in d]
        G = []
        for k in range(6):
            th = 3 * y * pts[k][:, None] * jd + 27 / 4 * pts[k][:, None] ** 2 * j2
            G.append(np.exp(th[:, :, None] - th[:, None, :]) * (v[k] - np.eye(3)))
        G = np.concatenate(G)
        n6 = 6 * N
        C = np.zeros((n6, n6), complex)
        for a in range(6):
            for b in range(6):
                if a == b:
                    K = -(1 / (np.pi * 1j)) * Q_on(N, x).T @ T - 0.5 * np.eye(N)
                else:
                    K = -(1 / (np.pi * 1j)) * Q_off(N, 2 * pts[a] / (d[b] * L) - 1).T @ T
                C[a * N:a * N + N, b * N:b * N + N] = K
        A = np.eye(3 * n6) - np.einsum("pq,qij->pjqi", C, G).reshape(3 * n6, 3 * n6)
        rhs = np.zeros((n6, 3, 3), complex)
        for i in range(3):
            rhs[:, i, i] = 1
        mu = np.linalg.solve(A, rhs.reshape(3 * n6, 3)).reshape(n6, 3, 3).transpose(0, 2, 1)
        f = np.einsum("pri,pij->prj", mu, G)
        ww = np.concatenate([dk * L / 2 * wt for dk in d])
        return -(1 / (2j * np.pi)) * np.einsum("p,prj->rj", ww, f)

    s1, y, h = 0.3 + 0.2j, 0.3, 2e-2
    vals = [first_row_data(y + k * h, s1) for k in (-2, -1, 0, 1, 2)]
    m1 = vals[2]
    p1, p2, p3 = m1[2]
    S = np.array([[w**2 * p3, w**2 * p1, w**2 * p2], [w * p2, w * p3, w * p1], [p1, p2, p3]])
    assert abs(S - m1).max() < 1e-9 and abs(p1 - np.conj(p2)) < 1e-9 and abs(p3.imag) < 1e-9
    d1 = lambda a: (a[0] - 8 * a[1] + 8 * a[3] - a[4]) / (12 * h)
    d2 = lambda a: (-a[0] + 16 * a[1] - 30 * a[2] + 16 * a[3] - a[4]) / (12 * h * h)
    r = d1([m[2, 1] for m in vals]) - 9 * np.conj(p2) ** 2 + 2j * y * p2 / np.sqrt(3)
    r3 = d1([m[2, 2] for m in vals]) - 9 * abs(p2) ** 2
    assert abs(r) < 1e-6 and abs(r3) < 1e-6, (r, r3)
    P = [-6 * np.sqrt(3) * m[2, 1].imag - 2 * (y + k * h) / 3 for k, m in zip((-2, -1, 0, 1, 2), vals)]
    p, dp, ddp = P[2], d1(P), d2(P)
    res = ddp - (dp**2 / (2 * p) + 1.5 * p**3 + 4 * y * p**2 + 2 * y**2 * p - 2 / (9 * p))
    assert abs(res) < 1e-5, res
    print("[ok] numerical solution at s1 = %s, y = %s: symmetries, system and P_IV (residual %.1e)" % (s1, y, abs(res)))


def main():
    check_algebra()
    check_lax()
    check_critical_points()
    numeric_part()
    print("ALL CHECKS PASSED: 3x3 Painleve IV parametrix")
    return 0


if __name__ == "__main__":
    sys.exit(main())
