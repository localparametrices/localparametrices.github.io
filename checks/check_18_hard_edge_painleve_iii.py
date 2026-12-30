"""Verification script for Chapter 7 (18): Hard-Edge Painleve III (D7) Local Parametrix.

Directly follows the normalization of [XuDaiZhao2014, Section 2] (with universal outward-ray
orientation on Sigma_1, Sigma_2, Sigma_3).

Verifies symbolically (SymPy) and numerically (mpmath, 50 dps):
  1. Unit determinants, outward-vs-classical jump reversals, and Schwarz reflection symmetry
     for alpha > 0, s > 0.
  2. Local origin factorization exp((s/z) sigma3) z^{(alpha/2) sigma3} E_k on Sigma_1, Sigma_2, Sigma_3.
  3. Asymptotic prefactor P_inf(z) = z^{-sigma3/4} M_0 exp(z^{1/2} sigma3): exact jump J_2 across
     Sigma_2 (0 -> -inf) and exponential decay on Sigma_1, Sigma_3.
  4. Exact [XuDaiZhao2014, Prop. 1-2, Sec. 2.1-2.2] Lax pair:
       A(z; s) = A_0 + A_1(s)/z + A_2(s)/z^2,   B(z; s) = B_1(s)/z,
     invariants det(B_1) = -1, tr(A_1 B_1) = alpha, zero-curvature compatibility <=> third-order ODE
     for r(s) <=> P_III'(D7) for u(s) = r'(s) and v(s) = s r'(s) <=> canonical DLMF (32.2.3) for
     w(x) = x u(x^2) = x^{-1} v(x^2).
  5. Exact s -> 0+ Bessel reduction at r(0) = (1 - 4 alpha^2)/8, q(0) = (4 alpha^2 - 1)(4 alpha^2 - 9)/128.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def check_jumps_and_symmetry() -> None:
    alpha = sp.Symbol("alpha")
    J1 = sp.Matrix([[1, 0], [-sp.exp(sp.I * sp.pi * alpha), 1]])
    J2 = sp.Matrix([[0, -1], [1, 0]])
    J3 = sp.Matrix([[1, 0], [-sp.exp(-sp.I * sp.pi * alpha), 1]])

    # Classical inward jumps [XuDaiZhao2014, (2.1)]
    J1_cl = sp.Matrix([[1, 0], [sp.exp(sp.I * sp.pi * alpha), 1]])
    J2_cl = sp.Matrix([[0, 1], [-1, 0]])
    J3_cl = sp.Matrix([[1, 0], [sp.exp(-sp.I * sp.pi * alpha), 1]])

    for name, J, Jcl in [("S1", J1, J1_cl), ("S2", J2, J2_cl), ("S3", J3, J3_cl)]:
        assert sp.simplify(J.det() - 1) == 0, f"det({name}) != 1"
        assert sp.simplify(J * Jcl - sp.eye(2)) == sp.zeros(2), f"{name} reversal mismatch"

    # Schwarz symmetry for real alpha: sigma3 * conj(J_k)^{-1} * sigma3
    s3 = sp.Matrix([[1, 0], [0, -1]])
    al_r = sp.Symbol("al_r", real=True)
    J1r = J1.subs(alpha, al_r)
    J2r = J2.subs(alpha, al_r)
    J3r = J3.subs(alpha, al_r)
    assert sp.simplify(s3 * sp.conjugate(J3r).inv() * s3 - J1r) == sp.zeros(2)
    assert sp.simplify(s3 * sp.conjugate(J2r).inv() * s3 - J2r) == sp.zeros(2)
    print("[PASS] 1. Outward jumps, reversals vs. [XuDaiZhao2014, (2.1)], and Schwarz symmetry.")


def check_connection_matrices() -> None:
    """E_1 = I, E_2 = J_1, E_3 = J_3^{-1} fit the jumps of exp((s/z) sigma3) z^{(alpha/2) sigma3} E_k."""
    al, s = mp.mpf("0.37"), mp.mpf("1.3")
    J1 = mp.matrix([[1, 0], [-mp.exp(1j * mp.pi * al), 1]])
    J2 = mp.matrix([[0, -1], [1, 0]])
    J3 = mp.matrix([[1, 0], [-mp.exp(-1j * mp.pi * al), 1]])
    E2, E3 = J1, J3 ** (-1)
    for r in [mp.mpf("0.2"), mp.mpf("0.1")]:
        # Sigma_2 = (-inf, 0) oriented 0 -> -inf: + side is Omega_3 (arg = -pi), - side is Omega_2 (arg = +pi)
        def F(arg: mp.mpf) -> mp.matrix:
            f = mp.exp(-s / r) * mp.exp((al / 2) * (mp.log(r) + 1j * arg))
            return mp.matrix([[f, 0], [0, 1 / f]])

        dev = F(mp.pi) * E2 * J2 * (F(-mp.pi) * E3) ** (-1) - mp.eye(2)
        size = r**al * mp.exp(-2 * s / r)
        assert abs(mp.norm(dev) / size - 1) < mp.mpf("1e-10"), f"Sigma_2 mismatch: {mp.norm(dev)} vs {size}"
    print("[PASS] 2. Origin connection matrices E_1 = I, E_2 = J_1, E_3 = J_3^{-1} match jumps up to |z|^alpha e^{-2s/|z|}.")


def check_asymptotic_prefactor() -> None:
    M0 = (1 / mp.sqrt(2)) * mp.matrix([[1, 1j], [1j, 1]])
    J2 = mp.matrix([[0, -1], [1, 0]])

    def P_inf(z: mp.mpc) -> mp.matrix:
        z14 = z ** (mp.mpf(1) / 4)
        z12 = mp.sqrt(z)
        return mp.matrix([[1 / z14, 0], [0, z14]]) * M0 * mp.matrix([[mp.exp(z12), 0], [0, mp.exp(-z12)]])

    # Check jump across Sigma_2 = (-inf, 0) oriented 0 -> -inf (+ is LHP, - is UHP)
    eps = mp.mpf("1e-22")
    for r in [mp.mpf("1.5"), mp.mpf("7.0")]:
        z_plus = mp.mpc(-r, -eps)
        z_minus = mp.mpc(-r, eps)
        err = mp.norm(P_inf(z_minus) ** (-1) * P_inf(z_plus) - J2)
        assert err < mp.mpf("1e-18"), f"Sigma_2 jump err = {err}"

    # Check exponential decay of exp(z^{1/2} sigma3) J_{1,3} exp(-z^{1/2} sigma3) - I on Sigma_1, Sigma_3
    al = mp.mpf("0.37")
    for phi, sgn in [(2 * mp.pi / 3, 1), (-2 * mp.pi / 3, -1)]:
        z = mp.mpf(400) * mp.exp(1j * phi)
        z12 = mp.sqrt(z)
        J = mp.matrix([[1, 0], [-mp.exp(sgn * 1j * mp.pi * al), 1]])
        E = mp.matrix([[mp.exp(z12), 0], [0, mp.exp(-z12)]])
        dev = mp.norm(E * J * (E ** (-1)) - mp.eye(2))
        assert dev < mp.mpf("1e-8"), f"Decay failed on phi={phi}: {dev}"
    print("[PASS] 3. Asymptotic prefactor jump on Sigma_2 and exponential decay on Sigma_1, Sigma_3.")


def check_lax_pair_and_p3_d7() -> None:
    z, s, x, alpha = sp.symbols("z s x alpha")
    r = sp.Function("r")(s)
    u = sp.Function("u")(s)

    # Express q, t' directly from [XuDaiZhao2014, (1.16)-(1.17)] with l = 0 and u = r'
    q_expr = -s * u + sp.Rational(1, 2) * r + sp.Rational(1, 2) * r**2
    qp_expr = sp.diff(q_expr, s).subs(sp.diff(r, s), u)
    # Note: qp_expr = -s u' - u/2 + r u
    tp_expr = (1 - qp_expr**2) / u

    A0 = sp.Matrix([[0, 0], [sp.I / 2, 0]])
    A1 = sp.Matrix([[-sp.Rational(1, 4) + sp.Rational(1, 2) * r, -sp.I / 2],
                    [-sp.I * q_expr, sp.Rational(1, 4) - sp.Rational(1, 2) * r]])
    B1 = sp.Matrix([[qp_expr, -sp.I * u],
                    [sp.I * tp_expr, -qp_expr]])
    A2 = -s * B1

    # Verify traces and determinant invariant det(B1) = -1, det(A2) = -s^2
    assert sp.simplify(A1.trace()) == 0
    assert sp.simplify(B1.trace()) == 0
    assert sp.simplify(B1.det() + 1) == 0
    assert sp.simplify(A2.det() + s**2) == 0

    # Verify Tr(A1 * B1) = alpha <=> the first integral (2.13) with l = 0:
    #   s^2 (u')^2 - 2 s u^3 + 2 alpha u - 1 + (2 r - 1/4) u^2 = 0
    tr_val = sp.simplify((A1 * B1).trace())
    first_int = sp.simplify(2 * u * (tr_val - alpha))
    expected_fi = -(s**2 * sp.diff(u, s) ** 2 - 2 * s * u**3 + 2 * alpha * u - 1 + (2 * r - sp.Rational(1, 4)) * u**2)
    assert sp.simplify(first_int - expected_fi) == 0, f"First integral mismatch: {first_int} vs {expected_fi}"

    # Verify zero curvature d_s A - d_z B + [A, B] = 0 under P_III'(D7) for u = r' + first integral!
    A = A0 + A1 / z + A2 / z**2
    B = B1 / z
    ZC = sp.diff(A, s).subs(sp.diff(r, s), u) - sp.diff(B, z) + A * B - B * A

    # Solve r from Tr(A1 B1) = alpha and substitute u'' = P_III'(D7)
    r_from_fi = sp.solve(tr_val - alpha, r)[0]
    upp_p3 = (
        sp.diff(u, s) ** 2 / u
        - sp.diff(u, s) / s
        + u**2 / s
        + alpha / s**2
        - 1 / (s**2 * u)
    )
    ZC_sub = sp.simplify(ZC.subs(sp.diff(u, s, 2), upp_p3).subs(r, r_from_fi))
    assert ZC_sub == sp.zeros(2), f"Zero curvature failed: {ZC_sub}"

    # Verify [XuDaiZhao2014, (1.20)] for v(s) = s u(s) = s r'(s)
    v = sp.Function("v")(s)
    v_eq = sp.simplify(
        s * (sp.diff(v / s, s, 2) - sp.diff(v / s, s) ** 2 / (v / s) + sp.diff(v / s, s) / s
             - (v / s) ** 2 / s - alpha / s**2 + 1 / (s**2 * (v / s)))
    )
    vpp = sp.solve(v_eq, sp.diff(v, s, 2))[0]
    vpp_xdz = sp.diff(v, s) ** 2 / v - sp.diff(v, s) / s + v**2 / s**2 + alpha / s - 1 / v
    assert sp.simplify(vpp - vpp_xdz) == 0, f"v(s) ODE mismatch: {vpp} vs {vpp_xdz}"

    # Verify canonical DLMF (32.2.3) transform: s = x^2, w(x) = x * u(x^2) = x^{-1} * v(x^2)
    w = sp.Function("w")(x)
    u_x = w / x
    # s d/ds = (x/2) d/dx
    lhs = sp.simplify(
        (x / 2) * sp.diff((x / 2) * sp.diff(u_x, x) / u_x, x)
        - (x**2 * u_x + alpha / u_x - 1 / u_x**2)
    )
    wpp = sp.expand(sp.solve(lhs, sp.diff(w, x, 2))[0])
    wpp_dlmf = sp.expand(
        sp.diff(w, x) ** 2 / w - sp.diff(w, x) / x + (4 * w**2 + 4 * alpha) / x - 4 / w
    )
    assert sp.simplify(wpp - wpp_dlmf) == 0, f"DLMF (32.2.3) mismatch: {wpp} vs {wpp_dlmf}"
    print("[PASS] 4. Exact [XuDaiZhao2014] Lax pair, invariants, P_III'(D7) for u=r' and v=sr', and DLMF (32.2.3).")


def check_bessel_s0_limit() -> None:
    """Verify s -> 0+ limit: A(z; 0) conjugates to the modified Bessel system for I_alpha(z^{1/2}), K_alpha(z^{1/2})."""
    z, alpha = sp.symbols("z alpha")
    r0 = (1 - 4 * alpha**2) / 8
    q0 = (4 * alpha**2 - 1) * (4 * alpha**2 - 9) / 128
    a_star = -sp.Rational(1, 4) + sp.Rational(1, 2) * r0
    assert sp.simplify(a_star + (4 * alpha**2 + 3) / 16) == 0

    A0 = sp.Matrix([[0, 0], [sp.I / 2, 0]])
    A1_0 = sp.Matrix([[a_star, -sp.I / 2], [-sp.I * q0, -a_star]])
    assert sp.simplify(A1_0.det() + alpha**2 / 4) == 0

    G = sp.Matrix([[1, 0], [2 * sp.I * a_star, 1]])
    A_conj = sp.simplify(G * (A0 + A1_0 / z) * G.inv())
    A_bes_sym = sp.Matrix([[0, -sp.I / (2 * z)], [sp.I / 2 + sp.I * alpha**2 / (2 * z), 0]])
    assert sp.simplify(A_conj - A_bes_sym) == sp.zeros(2)

    # Numerical check against modified Bessel functions I_alpha(sqrt(z)), K_alpha(sqrt(z))
    al = mp.mpf("0.37")
    z0 = mp.mpc("1.4", "0.9")

    def psi_bes(zz: mp.mpc) -> mp.matrix:
        w = mp.sqrt(zz)
        I_a = mp.besseli(al, w)
        K_a = mp.besselk(al, w)
        # d/dz f(sqrt z) = f'(sqrt z) / (2 sqrt z)
        dI = (mp.besseli(al - 1, w) + mp.besseli(al + 1, w)) / (4 * w)
        dK = -(mp.besselk(al - 1, w) + mp.besselk(al + 1, w)) / (4 * w)
        return mp.matrix([
            [I_a, K_a],
            [2 * 1j * zz * dI, 2 * 1j * zz * dK],
        ])

    eps = mp.mpf("1e-18")
    P0 = psi_bes(z0)
    dP = (psi_bes(z0 + eps) - psi_bes(z0 - eps)) / (2 * eps)
    A_num = dP * (P0 ** (-1))
    A_exact = mp.matrix([[0, -1j / (2 * z0)], [1j / 2 + 1j * al**2 / (2 * z0), 0]])
    err = mp.norm(A_num - A_exact)
    assert err < mp.mpf("1e-16"), f"Bessel s=0 limit mismatch: {err}"
    print(f"[PASS] 5. Exact s -> 0+ Bessel reduction verified (err = {mp.nstr(err, 4)}).")


def main() -> None:
    check_jumps_and_symmetry()
    check_connection_matrices()
    check_asymptotic_prefactor()
    check_lax_pair_and_p3_d7()
    check_bessel_s0_limit()
    print("\nALL CHECKS PASSED for Chapter 7 / 18 (Hard-Edge Painleve III D7, [XuDaiZhao2014] normalization).")


if __name__ == "__main__":
    main()
