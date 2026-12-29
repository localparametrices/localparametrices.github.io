#!/usr/bin/env python3
"""
Verification script for Chapter 14: Discrete-Lattice Saturated-Edge
and Euler Gamma Parametrix (BKMM2007, Liechty2012, DLMF Ch. 5 & 24).

Uses mpmath at mp.mp.dps = 50 (never mp.dps) and sympy for exact algebra.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 50

I2 = mp.matrix([[1, 0], [0, 1]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])
K_MAT = mp.matrix([[0, -1], [1, 0]])
K_INV = mp.matrix([[0, 1], [-1, 0]])


def mat_max_norm(A: mp.matrix) -> mp.mpf:
    return max(abs(A[i, j]) for i in range(A.rows) for j in range(A.cols))


def diag_pow(c: mp.mpc, p: mp.mpf | int) -> mp.matrix:
    """c^{p * sigma_3} = diag(c^p, c^{-p})."""
    v = mp.exp(p * mp.log(c))
    return mp.matrix([[v, 0], [0, 1 / v]])


def d0(zeta: mp.mpc, alpha: mp.mpc) -> mp.mpc:
    """Sector Omega_0 scalar Gamma factor: analytic on C \\ (-inf, 0]."""
    return (
        mp.sqrt(2 * mp.pi)
        / mp.gamma(alpha + zeta)
        * mp.exp((zeta + alpha - mp.mpf("0.5")) * mp.log(zeta) - zeta)
    )


def dpm(zeta: mp.mpc, alpha: mp.mpc) -> mp.mpc:
    """Sectors Omega_+ U Sigma_2 U Omega_- scalar Gamma factor: analytic on C \\ [0, inf)."""
    return (
        mp.gamma(1 - alpha - zeta)
        / mp.sqrt(2 * mp.pi)
        * mp.exp((zeta + alpha - mp.mpf("0.5")) * mp.log(-zeta) - zeta)
    )


def psi_gamma(zeta: mp.mpc, alpha: mp.mpc, phi: mp.mpf) -> mp.matrix:
    """Piecewise diagonal model solution Psi_Gamma(zeta; alpha)."""
    ang = mp.arg(zeta)
    val = d0(zeta, alpha) if abs(ang) < phi else dpm(zeta, alpha)
    return mp.matrix([[val, 0], [0, 1 / val]])


def j1(zeta: mp.mpc, alpha: mp.mpc) -> mp.matrix:
    f = 1 - mp.exp(2j * mp.pi * (alpha + zeta))
    return mp.matrix([[1 / f, 0], [0, f]])


def j3(zeta: mp.mpc, alpha: mp.mpc) -> mp.matrix:
    f = 1 - mp.exp(-2j * mp.pi * (alpha + zeta))
    return mp.matrix([[f, 0], [0, 1 / f]])


def m_psi(zeta: mp.mpc, alpha: mp.mpc, branch: str) -> mp.matrix:
    """Companion upper-triangular digamma matrix M_psi(zeta; alpha)."""
    if branch == "0":
        entry = (mp.digamma(alpha + zeta) - mp.log(zeta)) / (2j * mp.pi)
    else:
        entry = (mp.digamma(1 - alpha - zeta) - mp.log(-zeta)) / (2j * mp.pi)
    return mp.matrix([[1, entry], [0, 1]])


def test_1_jumps_and_det() -> mp.mpf:
    print("[Test 1] Jumps J_1, J_2, J_3 and det(Psi_Gamma) = 1")
    phi = mp.mpf(3) * mp.pi / 4
    alphas = [
        mp.mpf("0.2"),
        mp.mpf("0.5"),
        mp.mpf("0.73"),
        mp.mpc("0.4", "0.1"),  # satisfies |Im alpha| = 0.1 < 0.4 * tan(pi/4) = 0.4
    ]
    radii = [mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("3.5"), mp.mpf("12.0")]
    eps = mp.mpf("1e-47")

    max_jump_err = mp.mpf(0)
    max_det_err = mp.mpf(0)

    for alpha in alphas:
        for r in radii:
            # Sigma_1 (outward ray at +phi): + bank is Omega_+ (dpm), - bank is Omega_0 (d0)
            z1 = r * mp.exp(1j * phi)
            vp = dpm(z1, alpha)
            vm = d0(z1, alpha)
            P_p = mp.matrix([[vp, 0], [0, 1 / vp]])
            P_m = mp.matrix([[vm, 0], [0, 1 / vm]])
            max_jump_err = max(max_jump_err, mat_max_norm(P_p - P_m * j1(z1, alpha)))
            max_det_err = max(max_det_err, abs(mp.det(P_p) - 1), abs(mp.det(P_m) - 1))

            # Sigma_2 (outward 0 -> -inf): + bank is LHP (Omega_-), - bank is UHP (Omega_+)
            z2 = -r
            vp2 = dpm(z2 - 1j * eps, alpha)
            vm2 = dpm(z2 + 1j * eps, alpha)
            P_p2 = mp.matrix([[vp2, 0], [0, 1 / vp2]])
            P_m2 = mp.matrix([[vm2, 0], [0, 1 / vm2]])
            max_jump_err = max(max_jump_err, mat_max_norm(P_p2 - P_m2 * I2))
            max_det_err = max(max_det_err, abs(mp.det(P_p2) - 1))

            # Sigma_3 (outward ray at -phi): + bank is Omega_0 (d0), - bank is Omega_- (dpm)
            z3 = r * mp.exp(-1j * phi)
            vp3 = d0(z3, alpha)
            vm3 = dpm(z3, alpha)
            P_p3 = mp.matrix([[vp3, 0], [0, 1 / vp3]])
            P_m3 = mp.matrix([[vm3, 0], [0, 1 / vm3]])
            max_jump_err = max(max_jump_err, mat_max_norm(P_p3 - P_m3 * j3(z3, alpha)))
            max_det_err = max(max_det_err, abs(mp.det(P_p3) - 1), abs(mp.det(P_m3) - 1))

    # Cyclic monodromy identity J_1 J_2 J_3 = exp(-2*pi*i*(alpha + z - 1/2)*sigma_3)
    max_cyc_err = mp.mpf(0)
    for alpha in alphas:
        z = mp.mpc("0.37", "-0.19")
        lhs = j1(z, alpha) * I2 * j3(z, alpha)
        rhs = diag_pow(-mp.exp(-2j * mp.pi * (alpha + z)), 1)
        rhs2 = mp.matrix([[mp.exp(-2j * mp.pi * (alpha + z - mp.mpf("0.5"))), 0],
                          [0, mp.exp(2j * mp.pi * (alpha + z - mp.mpf("0.5")))]])
        max_cyc_err = max(max_cyc_err, mat_max_norm(lhs - rhs), mat_max_norm(lhs - rhs2))

    print(f"  max jump residual   = {mp.nstr(max_jump_err, 6)}")
    print(f"  max det-1 residual  = {mp.nstr(max_det_err, 6)}")
    print(f"  max cyclic residual = {mp.nstr(max_cyc_err, 6)}")
    assert max_jump_err < mp.mpf("1e-45"), f"Jump error too large: {max_jump_err}"
    assert max_det_err < mp.mpf("1e-46"), f"Det error too large: {max_det_err}"
    assert max_cyc_err < mp.mpf("1e-46"), f"Cyclic error too large: {max_cyc_err}"
    return max_jump_err


def test_2_stirling_bernoulli_sympy_and_mpmath() -> mp.mpf:
    print("[Test 2] Stirling Bernoulli coefficients (sympy exact + mpmath all 3 sectors)")
    a, t = sp.symbols("a t")
    B2 = sp.bernoulli(2, a)
    B3 = sp.bernoulli(3, a)
    B4 = sp.bernoulli(4, a)
    assert sp.simplify(B2 - (a**2 - a + sp.Rational(1, 6))) == 0
    assert sp.simplify(B3 - a * (a - sp.Rational(1, 2)) * (a - 1)) == 0
    assert sp.simplify(B4 - (a**4 - 2 * a**3 + a**2 - sp.Rational(1, 30))) == 0

    for k in range(2, 6):
        assert sp.simplify(sp.bernoulli(k, 1 - a) - (-1) ** k * sp.bernoulli(k, a)) == 0

    # Exponentiate log series sum_{k=2}^4 (-1)^{k-1} B_k(a)/(k(k-1)) t^{k-1}
    log_s = sum((-1) ** (k - 1) * sp.bernoulli(k, a) / (k * (k - 1)) * t ** (k - 1) for k in range(2, 5))
    exp_s = sp.series(sp.exp(log_s), t, 0, 4).removeO()
    exp_inv = sp.series(sp.exp(-log_s), t, 0, 4).removeO()

    d1_sp = sp.simplify(exp_s.coeff(t, 1))
    d2_sp = sp.simplify(exp_s.coeff(t, 2))
    d3_sp = sp.simplify(exp_s.coeff(t, 3))
    d2m_sp = sp.simplify(exp_inv.coeff(t, 2))

    assert sp.simplify(d1_sp - (-B2 / 2)) == 0
    assert sp.simplify(d2_sp - (B2**2 / 8 + B3 / 6)) == 0
    assert sp.simplify(d2m_sp - (B2**2 / 8 - B3 / 6)) == 0
    assert sp.simplify(d3_sp - (-B4 / 12 - B2 * B3 / 12 - B2**3 / 48)) == 0

    # Special values at alpha = 0 and alpha = 1/2
    assert d1_sp.subs(a, 0) == sp.Rational(-1, 12)
    assert d2_sp.subs(a, 0) == sp.Rational(1, 288)
    assert d3_sp.subs(a, 0) == sp.Rational(139, 51840)
    assert d1_sp.subs(a, sp.Rational(1, 2)) == sp.Rational(1, 24)
    assert d2_sp.subs(a, sp.Rational(1, 2)) == sp.Rational(1, 1152)
    assert d3_sp.subs(a, sp.Rational(1, 2)) == sp.Rational(-1003, 414720)
    print("  sympy exact identities for B_2, B_3, B_4 and Psi_1, Psi_2, Psi_3: PASS")

    # Numerical check in all 3 sectors (Omega_0, Omega_+, Omega_-) + Sigma_2
    phi = mp.mpf(3) * mp.pi / 4
    angles = [mp.mpf(0), mp.mpf(2) * mp.pi / 5, -mp.mpf(2) * mp.pi / 5,
              mp.mpf(5) * mp.pi / 6, -mp.mpf(5) * mp.pi / 6, mp.pi]
    max_coeff_rel_err = mp.mpf(0)

    for alpha in [mp.mpf("0"), mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73"), mp.mpc("0.4", "0.1")]:
        B2v = alpha**2 - alpha + mp.mpf(1) / 6
        B3v = alpha * (alpha - mp.mpf("0.5")) * (alpha - 1)
        B4v = alpha**4 - 2 * alpha**3 + alpha**2 - mp.mpf(1) / 30
        B5v = alpha**5 - mp.mpf("2.5") * alpha**4 + mp.mpf(5) / 3 * alpha**3 - mp.mpf(1) / 6 * alpha

        c1 = -B2v / 2
        c2 = B3v / 6
        c3 = -B4v / 12
        c4 = B5v / 20

        psi1 = c1 * SIGMA3
        psi2 = (c1**2 / 2) * I2 + c2 * SIGMA3
        psi3 = (c1 * c2) * I2 + (c3 + c1**3 / 6) * SIGMA3
        d4 = c4 + c1 * c3 + c2**2 / 2 + c1**2 * c2 / 2 + c1**4 / 24
        d4m = -c4 + c1 * c3 + c2**2 / 2 - c1**2 * c2 / 2 + c1**4 / 24
        psi4 = mp.matrix([[d4, 0], [0, d4m]])

        for ang in angles:
            r = mp.mpf("200")
            z = r * mp.exp(1j * ang) if ang != mp.pi else -r
            P = psi_gamma(z, alpha, phi)
            rem4 = (P - I2 - psi1 / z - psi2 / z**2 - psi3 / z**3) * z**4
            err = mat_max_norm(rem4 - psi4)
            max_coeff_rel_err = max(max_coeff_rel_err, err)

    print(f"  max |(Psi - sum_{{k=0}}^3 Psi_k z^{{-k}})*z^4 - Psi_4| at r=200 = {mp.nstr(max_coeff_rel_err, 6)}")
    assert max_coeff_rel_err < mp.mpf("2e-3"), f"Stirling residual too large: {max_coeff_rel_err}"
    return max_coeff_rel_err


def test_3_symmetries_origin_and_boundary() -> mp.mpf:
    print("[Test 3] Schwarz symmetry, shift identity, reflection duality, origin, and alpha=0,1")
    phi = mp.mpf(3) * mp.pi / 4
    max_err = mp.mpf(0)

    # Origin limit at alpha = 1/2 (O(eps * log(eps)) ~ 1e-38 at eps = 1e-40)
    eps = mp.mpf("1e-40")
    origin_err = max(abs(d0(eps, mp.mpf("0.5")) - mp.sqrt(2)), abs(dpm(-eps, mp.mpf("0.5")) - 1 / mp.sqrt(2)))
    print(f"  origin limit residual (eps=1e-40)  = {mp.nstr(origin_err, 6)}")
    assert origin_err < mp.mpf("1e-37"), f"Origin error too large: {origin_err}"

    # Boundary alpha = 0 vs alpha = 1: Psi_Gamma(z; 1) == Psi_Gamma(z; 0)
    for z in [mp.mpc("1.4", "0.7"), mp.mpc("-1.2", "0.5"), mp.mpc("-1.5", "-0.6"), mp.mpf("-2.3")]:
        max_err = max(max_err, mat_max_norm(psi_gamma(z, mp.mpf(1), phi) - psi_gamma(z, mp.mpf(0), phi)))

    # Shift identity d(z; alpha+1) = (z / (z + alpha)) d(z; alpha)
    for alpha in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73")]:
        for z in [mp.mpc("1.4", "0.7"), mp.mpc("-1.2", "0.5"), mp.mpc("-1.5", "-0.6")]:
            lhs = psi_gamma(z, alpha + 1, phi)
            rhs = diag_pow(z / (z + alpha), 1) * psi_gamma(z, alpha, phi)
            max_err = max(max_err, mat_max_norm(lhs - rhs))
            # Schwarz symmetry
            max_err = max(max_err, mat_max_norm(psi_gamma(z, alpha, phi).conjugate() - psi_gamma(mp.conj(z), alpha, phi)))

    # Reflection duality in overlap sector |arg z| < pi - phi = pi/4
    for alpha in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73")]:
        z = mp.mpf("1.7") * mp.exp(mp.mpc("0", "0.15"))
        max_err = max(max_err, abs(dpm(-z, 1 - alpha) - 1 / d0(z, alpha)))
        max_err = max(max_err, abs(d0(z, 1 - alpha) - 1 / dpm(-z, alpha)))

    print(f"  max symmetry/shift/boundary residual = {mp.nstr(max_err, 6)}")
    assert max_err < mp.mpf("1e-46"), f"Symmetry error too large: {max_err}"
    return max_err


def test_4_pole_zero_and_residues() -> mp.mpf:
    print("[Test 4] Pole/zero cancellation and one-sided residues at -k-alpha and m+1-alpha")
    max_ratio_err = mp.mpf(0)
    max_res_err = mp.mpf(0)
    delta = mp.mpf("1e-20")

    for alpha in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73")]:
        # Lattice points zeta = -k - alpha (k = 0, 1, 2, 3)
        for k in range(4):
            z0 = -(k + alpha)
            for sgn in (1, -1):
                z = z0 + sgn * 1j * delta
                # Use expm1 to avoid cancellation
                exact_ratio = -mp.expm1(sgn * 2j * mp.pi * (z - z0))
                comp_ratio = d0(z, alpha) / dpm(z, alpha)
                max_ratio_err = max(max_ratio_err, abs(comp_ratio - exact_ratio) / abs(exact_ratio))

                # Residue of d0^{-1} at -k - alpha from C_+-
                exact_res = (
                    sgn * 1j
                    / (mp.factorial(k) * mp.sqrt(2 * mp.pi))
                    * mp.exp((k + mp.mpf("0.5")) * mp.log(k + alpha) - (k + alpha))
                )
                approx_res = (z - z0) / d0(z, alpha)
                max_res_err = max(max_res_err, abs(approx_res - exact_res) / abs(exact_res))

            # Verify finite positive value d_pm(-k - alpha; alpha)
            expected_dpm = (
                mp.factorial(k) / mp.sqrt(2 * mp.pi)
                * mp.exp(-(k + mp.mpf("0.5")) * mp.log(k + alpha) + (k + alpha))
            )
            max_res_err = max(max_res_err, abs(dpm(z0, alpha) - expected_dpm) / abs(expected_dpm))

        # Poles of Gamma(1 - alpha - zeta) at zeta = m + 1 - alpha (m = 0, 1, 2)
        for m in range(3):
            zp = m + 1 - alpha
            for sgn in (1, -1):
                z = zp + sgn * 1j * delta
                exact_res_p = (
                    sgn * 1j
                    / (mp.factorial(m) * mp.sqrt(2 * mp.pi))
                    * mp.exp((m + mp.mpf("0.5")) * mp.log(zp) - zp)
                )
                approx_res_p = (z - zp) * dpm(z, alpha)
                max_res_err = max(max_res_err, abs(approx_res_p - exact_res_p) / abs(exact_res_p))

            # Verify finite positive value d_0(m + 1 - alpha; alpha)
            expected_d0 = (
                mp.sqrt(2 * mp.pi) / mp.factorial(m)
                * mp.exp((m + mp.mpf("0.5")) * mp.log(zp) - zp)
            )
            max_res_err = max(max_res_err, abs(d0(zp, alpha) - expected_d0) / abs(expected_d0))

    print(f"  max relative ratio residual   = {mp.nstr(max_ratio_err, 6)}")
    print(f"  max relative residue residual = {mp.nstr(max_res_err, 6)}")
    assert max_ratio_err < mp.mpf("1e-18"), f"Ratio error too large: {max_ratio_err}"
    assert max_res_err < mp.mpf("1e-18"), f"Residue error too large: {max_res_err}"
    return max(max_ratio_err, max_res_err)


def test_5_digamma_and_lattice_product() -> mp.mpf:
    print("[Test 5] Digamma companion M_psi and finite-lattice product identity Pi_N / e^{N g_cap}")
    phi = mp.mpf(3) * mp.pi / 4
    max_err = mp.mpf(0)

    # M_psi jumps and log-derivative identity
    for alpha in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73")]:
        for r in [mp.mpf("0.4"), mp.mpf("2.1"), mp.mpf("7.0")]:
            z1 = r * mp.exp(1j * phi)
            j1_psi = mp.matrix([[1, -mp.exp(2j * mp.pi * (alpha + z1)) / (1 - mp.exp(2j * mp.pi * (alpha + z1)))], [0, 1]])
            max_err = max(max_err, mat_max_norm(m_psi(z1, alpha, "pm") - m_psi(z1, alpha, "0") * j1_psi))

            z3 = r * mp.exp(-1j * phi)
            j3_psi = mp.matrix([[1, -mp.exp(-2j * mp.pi * (alpha + z3)) / (1 - mp.exp(-2j * mp.pi * (alpha + z3)))], [0, 1]])
            max_err = max(max_err, mat_max_norm(m_psi(z3, alpha, "0") - m_psi(z3, alpha, "pm") * j3_psi))

        # Log-derivative identity d'(z)/d(z) = (alpha - 1/2)/z - 2*pi*i * [M_psi]_{12}
        for z, br in [(mp.mpc("1.8", "0.9"), "0"), (mp.mpc("-1.8", "0.9"), "pm"), (mp.mpc("-1.8", "-0.9"), "pm")]:
            f = d0 if br == "0" else dpm
            dprime_over_d = mp.diff(lambda w: mp.log(f(w, alpha)), z)
            rhs = (alpha - mp.mpf("0.5")) / z - 2j * mp.pi * m_psi(z, alpha, br)[0, 1]
            max_err = max(max_err, abs(dprime_over_d - rhs))

    # Finite-lattice product identity Pi_N(z) * exp(-N g_cap(z))
    N = 7
    M = 14
    a = mp.mpf("-0.3")
    b = a + mp.mpf(M) / N
    alpha = mp.mpf("0.37")
    xs = [a + (k + alpha) / N for k in range(M)]
    a_eff = a + (alpha - mp.mpf("0.5")) / N
    b_eff = b + (alpha - mp.mpf("0.5")) / N

    def pi_N(z: mp.mpc) -> mp.mpc:
        p = mp.mpc(1)
        for xk in xs:
            p *= z - xk
        return p

    def g_cap(z: mp.mpc, left: mp.mpf, right: mp.mpf) -> mp.mpc:
        return (z - left) * mp.log(z - left) - (z - right) * mp.log(z - right) - (right - left)

    for z in [mp.mpc("0.5", "0.8"), mp.mpc("2.5", "0.4"), mp.mpc("-1.1", "-0.6")]:
        lhs = pi_N(z) * mp.exp(-N * g_cap(z, a, b))
        pref = mp.exp((mp.mpf("0.5") - alpha) * (mp.log(z - a) - mp.log(z - b)))
        rhs = pref * d0(N * (z - b), 1 - alpha) / d0(N * (z - a), 1 - alpha)
        max_err = max(max_err, abs(lhs - rhs) / abs(lhs))

        lhs_eff = pi_N(z) * mp.exp(-N * g_cap(z, a_eff, b_eff))
        rhs_eff = d0(N * (z - b_eff), mp.mpf("0.5")) / d0(N * (z - a_eff), mp.mpf("0.5"))
        max_err = max(max_err, abs(lhs_eff - rhs_eff) / abs(lhs_eff))

    # Exact relation D_{N,eff}(z) = D_tilde(z) * (1 - exp(+-2*pi*i*u)) in C_+-
    for z, sgn in [(mp.mpc("0.65", "0.35"), 1), (mp.mpc("0.65", "-0.35"), -1)]:
        u = N * (z - a_eff) - mp.mpf("0.5")
        D_eff = d0(N * (z - b_eff), mp.mpf("0.5")) / d0(N * (z - a_eff), mp.mpf("0.5"))
        D_tilde = dpm(N * (z - b_eff), mp.mpf("0.5")) / d0(N * (z - a_eff), mp.mpf("0.5"))
        max_err = max(max_err, abs(D_eff - D_tilde * (1 - mp.exp(sgn * 2j * mp.pi * u))) / abs(D_eff))

    # Exact cancellation Pi_N(x)^2 = 4 sin^2(pi u) exp(N(g_+ + g_-)) D_tilde(x)^2
    for x in [mp.mpf("0.5") * (a_eff + b_eff), xs[3] + mp.mpf("0.017"), xs[5]]:
        u = N * (x - a_eff) - mp.mpf("0.5")
        D_tilde_x = dpm(N * (x - b_eff), mp.mpf("0.5")) / d0(N * (x - a_eff), mp.mpf("0.5"))
        g_sum = 2 * ((x - a_eff) * mp.log(x - a_eff) + (b_eff - x) * mp.log(b_eff - x) - (b_eff - a_eff))
        lhs_sq = pi_N(x) ** 2
        rhs_sq = 4 * mp.sin(mp.pi * u) ** 2 * mp.exp(N * g_sum) * D_tilde_x**2
        max_err = max(max_err, abs(lhs_sq - rhs_sq) / max(abs(lhs_sq), mp.mpf(1)))

    # Leading asymptotics of M_psi(z; alpha) in both branches (0 and pm) for general alpha
    max_mpsi_rem = mp.mpf(0)
    for alpha_t in [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.73")]:
        B2_t = alpha_t**2 - alpha_t + mp.mpf(1) / 6
        for ang_t, br_t in [(mp.mpf("0.7"), "0"), (mp.mpf("2.6"), "pm"), (mp.mpf("-2.6"), "pm")]:
            zb = mp.mpf("400") * mp.exp(1j * ang_t)
            lead_t = (alpha_t - mp.mpf("0.5")) / (2j * mp.pi * zb) - B2_t / (4j * mp.pi * zb**2)
            rem_t = abs((m_psi(zb, alpha_t, br_t)[0, 1] - lead_t) * zb**3)
            max_mpsi_rem = max(max_mpsi_rem, rem_t)
    print(f"  M_psi general-alpha O(z^{{-3}}) scaled rem at |z|=400: {mp.nstr(max_mpsi_rem, 5)}")
    assert max_mpsi_rem < mp.mpf("1e-2")

    # Leading asymptotics of D_tilde(z) at alpha_eff = 1/2: 1 + (1/(24N))(1/(z-b_eff) - 1/(z-a_eff))
    N_big = 200
    z_mid = mp.mpc("0.7", "0.2")
    D_tilde_big = dpm(N_big * (z_mid - b_eff), mp.mpf("0.5")) / d0(N_big * (z_mid - a_eff), mp.mpf("0.5"))
    D_tilde_lead = 1 + (1 / (mp.mpf(24) * N_big)) * (1 / (z_mid - b_eff) - 1 / (z_mid - a_eff))
    dtilde_rem = abs(D_tilde_big - D_tilde_lead) * N_big**2
    print(f"  D_tilde O(N^{{-2}}) scaled remainder at N=200: {mp.nstr(dtilde_rem, 5)}")
    assert dtilde_rem < mp.mpf("0.05")

    print(f"  max exact digamma/product residual = {mp.nstr(max_err, 6)}")
    assert max_err < mp.mpf("1e-45"), f"Digamma/product error too large: {max_err}"
    return max_err


def test_6_bkmm_particle_hole_reductions() -> None:
    print("[Test 6] BKMM particle-hole jump reductions to Airy (Ch. 1) and Painleve II (Ch. 5)")
    phi_p, phi_s, theta, d = sp.symbols("phi_p phi_s theta d")
    phi_m = -phi_p

    K = sp.Matrix([[0, -1], [1, 0]])
    Ki = K.inv()
    N_airy = (sp.Integer(1) / sp.sqrt(2)) * sp.Matrix([[1, sp.I], [sp.I, 1]])
    N_airy_i = N_airy.inv()
    J3_airy = sp.Matrix([[0, -1], [1, 0]])
    Psi1_airy = sp.Rational(1, 48) * sp.Matrix([[1, 6 * sp.I], [6 * sp.I, -1]])

    # Exact 3-matrix band factorization
    L_f = sp.Matrix([[1, -d**2 * sp.exp(2 * phi_m)], [0, 1]])
    C_f = sp.Matrix([[0, d**2], [-d**(-2), 0]])
    R_f = sp.Matrix([[1, -d**2 * sp.exp(2 * phi_p)], [0, 1]])
    J_UT_band = sp.Matrix([[sp.exp(2 * phi_m), 0], [-d**(-2), sp.exp(2 * phi_p)]])
    assert sp.simplify(L_f * C_f * R_f - J_UT_band) == sp.zeros(2)

    # Conjugation by K maps saturated jumps directly to Airy jumps (Ch. 1)
    assert sp.simplify(Ki * sp.Matrix([[1, 0], [-sp.exp(-2 * phi_s), 1]]) * K
                       - sp.Matrix([[1, sp.exp(-2 * phi_s)], [0, 1]])) == sp.zeros(2)
    assert sp.simplify(Ki * sp.Matrix([[1, -sp.exp(2 * phi_s)], [0, 1]]) * K
                       - sp.Matrix([[1, 0], [sp.exp(2 * phi_s), 1]])) == sp.zeros(2)
    assert sp.simplify(Ki * sp.Matrix([[0, 1], [-1, 0]]) * K
                       - sp.Matrix([[0, 1], [-1, 0]])) == sp.zeros(2)

    # Airy prefactor holomorphy and Psi_1 conjugation
    assert sp.simplify(J3_airy.inv() * K * N_airy_i * (sp.I * sp.Matrix([[1, 0], [0, -1]]))
                       - K * N_airy_i) == sp.zeros(2)
    assert sp.simplify(K * Psi1_airy * Ki + Psi1_airy) == sp.zeros(2)

    # Painleve II (Hastings-McLeod, s1=1, s2=0, s3=-1) reduction (Ch. 5)
    S1 = sp.Matrix([[1, 0], [1, 1]])
    S6 = sp.Matrix([[1, -1], [0, 1]])
    assert sp.simplify(Ki * S6 * S1 - sp.Matrix([[1, 1], [0, 1]])) == sp.zeros(2)
    assert sp.simplify(K * sp.Matrix([[1, 0], [sp.exp(2 * phi_s), 1]]) * Ki
                       - sp.Matrix([[1, -sp.exp(2 * phi_s)], [0, 1]])) == sp.zeros(2)
    assert sp.simplify(K * sp.Matrix([[0, 1], [-1, 0]]) * Ki
                       - sp.Matrix([[0, 1], [-1, 0]])) == sp.zeros(2)
    assert sp.simplify(K * sp.Matrix([[sp.exp(2 * phi_p), 1], [0, sp.exp(-2 * phi_p)]]) * Ki
                       - sp.Matrix([[sp.exp(2 * phi_m), 0], [-1, sp.exp(2 * phi_p)]])) == sp.zeros(2)

    e_mt = sp.Matrix([[sp.exp(-sp.I * theta), 0], [0, sp.exp(sp.I * theta)]])
    assert sp.simplify(e_mt * K * e_mt - K) == sp.zeros(2)
    print("  sympy exact Airy & Painleve II particle-hole identities: PASS")

    # Numerical cross-check of saturated-strip jump cancellation in mpmath
    z_test = mp.mpc("0.8", "0.25")
    N_t = 5
    a_e = mp.mpf("-0.2")
    b_e = mp.mpf("1.8")
    M_t = 10
    xs_t = [a_e + (k + mp.mpf("0.5")) / N_t for k in range(M_t)]
    pi_val = mp.mpc(1)
    for xk in xs_t:
        pi_val *= z_test - xk
    g_c = (z_test - a_e) * mp.log(z_test - a_e) - (z_test - b_e) * mp.log(z_test - b_e) - (b_e - a_e)
    g_val = mp.mpc("0.3", "0.7")
    ell_val = mp.mpf("0.4")
    V_val = mp.mpc("1.1", "-0.2")
    w_val = mp.exp(-N_t * V_val)
    phi_val = mp.mpf("0.5") * (V_val + ell_val) - g_val
    h_val = g_val - g_c - mp.mpf("0.5") * ell_val
    u_val = N_t * (z_test - a_e) - mp.mpf("0.5")
    D_tilde = dpm(N_t * (z_test - b_e), mp.mpf("0.5")) / d0(N_t * (z_test - a_e), mp.mpf("0.5"))

    # Upper strip: U_T = U_out * L_+, check Gamma_+ jump U_T^{-1} U_out
    L_raw_p = mp.matrix([[1, 0], [(mp.exp(2j * mp.pi * u_val) - 1) / w_val, 1]])
    Pi_inv = mp.matrix([[1 / pi_val, 0], [0, pi_val]])
    eh_inv = mp.matrix([[mp.exp(-N_t * h_val), 0], [0, mp.exp(N_t * h_val)]])
    U_out_rel = Pi_inv * eh_inv
    U_T_rel = L_raw_p * Pi_inv * eh_inv
    J_gp = U_T_rel ** -1 * U_out_rel
    J_gp_expected = mp.matrix([[1, 0], [mp.exp(2 * N_t * phi_val) / (D_tilde**2 * (1 - mp.exp(2j * mp.pi * u_val))), 1]])
    err_gp = mat_max_norm(J_gp - J_gp_expected)

    # Lower strip: z_test conjugated; U_T = U_out * L_-, check Gamma_- jump U_out^{-1} U_T
    z_m = mp.conj(z_test)
    pi_m = mp.conj(pi_val)
    g_cm = mp.conj(g_c)
    g_m = mp.conj(g_val)
    V_m = mp.conj(V_val)
    w_m = mp.exp(-N_t * V_m)
    phi_m_v = mp.mpf("0.5") * (V_m + ell_val) - g_m
    h_m = g_m - g_cm - mp.mpf("0.5") * ell_val
    u_m = N_t * (z_m - a_e) - mp.mpf("0.5")
    D_tilde_m = dpm(N_t * (z_m - b_e), mp.mpf("0.5")) / d0(N_t * (z_m - a_e), mp.mpf("0.5"))
    L_raw_m = mp.matrix([[1, 0], [(1 - mp.exp(-2j * mp.pi * u_m)) / w_m, 1]])
    Pi_inv_m = mp.matrix([[1 / pi_m, 0], [0, pi_m]])
    eh_inv_m = mp.matrix([[mp.exp(-N_t * h_m), 0], [0, mp.exp(N_t * h_m)]])
    U_out_rel_m = Pi_inv_m * eh_inv_m
    U_T_rel_m = L_raw_m * Pi_inv_m * eh_inv_m
    J_gm = U_out_rel_m ** -1 * U_T_rel_m
    J_gm_expected = mp.matrix([[1, 0], [mp.exp(2 * N_t * phi_m_v) / (D_tilde_m**2 * (1 - mp.exp(-2j * mp.pi * u_m))), 1]])
    err_gm = mat_max_norm(J_gm - J_gm_expected)

    # Check real-axis jump J_{U_T} at x = 0.8 (with g_+ - g_- = 2*pi*i * rho_int, V real)
    x_r = mp.mpf("0.8")
    pi_r = mp.mpf(1)
    for xk in xs_t:
        pi_r *= x_r - xk
    V_r = mp.mpf("0.7")
    w_r = mp.exp(-N_t * V_r)
    u_r = N_t * (x_r - a_e) - mp.mpf("0.5")
    gp_r = mp.mpc("0.2", "0.9")
    gm_r = mp.conj(gp_r)
    gcp_r = (x_r - a_e) * mp.log(x_r - a_e) + (b_e - x_r) * (mp.log(b_e - x_r) + 1j * mp.pi) - (b_e - a_e)
    gcm_r = mp.conj(gcp_r)
    hp_r = gp_r - gcp_r - mp.mpf("0.5") * ell_val
    hm_r = gm_r - gcm_r - mp.mpf("0.5") * ell_val
    phip_r = mp.mpf("0.5") * (V_r + ell_val) - gp_r
    phim_r = mp.mpf("0.5") * (V_r + ell_val) - gm_r
    Dt_r = dpm(N_t * (x_r - b_e), mp.mpf("0.5")) / d0(N_t * (x_r - a_e), mp.mpf("0.5"))

    Lp_r = mp.matrix([[1, 0], [(mp.exp(2j * mp.pi * u_r) - 1) / w_r, 1]])
    Lm_r = mp.matrix([[1, 0], [(1 - mp.exp(-2j * mp.pi * u_r)) / w_r, 1]])
    Pi_inv_r = mp.matrix([[1 / pi_r, 0], [0, pi_r]])
    UT_p_r = Lp_r * Pi_inv_r * mp.matrix([[mp.exp(-N_t * hp_r), 0], [0, mp.exp(N_t * hp_r)]])
    UT_m_r = Lm_r * Pi_inv_r * mp.matrix([[mp.exp(-N_t * hm_r), 0], [0, mp.exp(N_t * hm_r)]])
    J_ut_r = UT_m_r ** -1 * UT_p_r
    J_ut_expected = mp.matrix([
        [mp.exp(-N_t * (hp_r - hm_r)), 0],
        [-mp.exp(N_t * (phip_r + phim_r)) / Dt_r**2, mp.exp(N_t * (hp_r - hm_r))],
    ])
    err_ut_r = mat_max_norm(J_ut_r - J_ut_expected)

    print(f"  max Gamma_+ jump residual = {mp.nstr(err_gp, 6)}")
    print(f"  max Gamma_- jump residual = {mp.nstr(err_gm, 6)}")
    print(f"  max real-axis J_UT resid  = {mp.nstr(err_ut_r, 6)}")
    assert err_gp < mp.mpf("1e-45"), f"Gamma_+ residual too large: {err_gp}"
    assert err_gm < mp.mpf("1e-45"), f"Gamma_- residual too large: {err_gm}"
    assert err_ut_r < mp.mpf("1e-45"), f"J_UT residual too large: {err_ut_r}"


def main() -> None:
    print("=== Verification: Chapter 14 (Discrete-Lattice Saturated-Edge & Euler Gamma) ===")
    print(f"mpmath precision: mp.mp.dps = {mp.mp.dps}")
    test_1_jumps_and_det()
    test_2_stirling_bernoulli_sympy_and_mpmath()
    test_3_symmetries_origin_and_boundary()
    test_4_pole_zero_and_residues()
    test_5_digamma_and_lattice_product()
    test_6_bkmm_particle_hole_reductions()
    print("=== ALL CHAPTER 14 CHECKS PASSED ===")


if __name__ == "__main__":
    main()
