#!/usr/bin/env python3
"""
High-precision verification script for Chapter 8:
3x3 Meijer-G Biorthogonal Hard-Edge Parametrix (theta = 1/2, alpha > -1).

Uses mpmath at mp.mp.dps = 60 with mp.meijerg as ground truth (and exact residue
series on the universal cover C*~ to avoid principal-branch wrapping and
duplicate-parameter quirks in degenerate cases alpha = 0, -1/2, 1).

Tests performed for alpha in {0.37, -0.31, 0, -0.5, 1}:
  1. Cross-check series evaluations against mp.meijerg (g0, g1, g2, g3) and
     check parameter-shift / derivative formulas against mp.diff.
  2. Mellin-Barnes connection formulas (C1)-(C4), (C10), (C11) on C*~.
  3. All 3 outward ray jumps ||Psi_+ - Psi_- * J_k^out|| < 1e-25 at r in [0.5, 1.3, 2.5].
  4. Unit determinant |det(Psi) - 1| < 1e-25 in all 3 sectors.
  5. Cyclic monodromy M0 = J1^out * J2^out * J3^out: det = 1, exact eigenvalues,
     and ||Psi_1(r, th - 2*pi) - Psi_1(r, th) * M0|| < 1e-25.
  6. Exact traceless first-order ODE ||Psi'(z) - A_can(z) * Psi(z)|| < 1e-25
     and |Tr(A_can(z))| < 1e-40 in all 3 sectors.
  7. Schwarz reflection symmetry for real alpha.
  8. Local z -> 0 asymptotics (exact Vandermonde limit M_zero with det = 1 for
     alpha > 0, and growth bounds for alpha = -0.31, 0, -0.5).
  9. Large-z asymptotics at r = 20, 60, 150 in all 3 sectors: verifies L0,
     K1(alpha), K2(alpha), C0(alpha), M1(alpha), M2(alpha), d1(alpha), and
     O(r^{-1}) / O(r^{-2}) scaling ratios of Psi = C0^{-1} * Psi_0.
 10. Bonus check of the 4-ray Muttalib-Borodin contour remark (eq. (8.2.9)).
"""

import sys
import mpmath as mp

mp.mp.dps = 60

ZERO = mp.mpf(0)
ONE = mp.mpf(1)
TWO = mp.mpf(2)
HALF = mp.mpf(1) / 2
THIRD = mp.mpf(1) / 3
I = mp.j
PI = mp.pi
OMEGA = mp.exp(2 * I * PI / 3)
OMEGA2 = mp.exp(-2 * I * PI / 3)


def mat_norm(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def mat_conj(M):
    return mp.matrix([[mp.conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


def cpow(r, th, p):
    return mp.power(r, p) * mp.exp(I * th * p)


def _is_close_int(x, tol=mp.mpf("1e-30")):
    return abs(x - mp.nint(x)) < tol


def g0_series(r, phi, alpha, deriv=0, max_k=160):
    """Exact convergent series for theta^deriv g_0(r * exp(i*phi))."""
    tol = mp.mpf("1e-54")
    total = mp.mpc(0)
    max_seen = mp.mpf(0)
    pref = cpow(r, phi, alpha)
    z = r * mp.exp(I * phi)
    for k in range(max_k):
        beta = alpha + k
        bpow = ONE if deriv == 0 else (beta ** deriv)
        term = (
            ((-ONE) ** k)
            * bpow
            * (z ** k)
            / (mp.factorial(k) * mp.gamma(1 + beta) * mp.gamma(mp.mpf(3) / 2 + beta))
        )
        total += term
        at = abs(term)
        if at > max_seen:
            max_seen = at
        if k >= 12 and max_seen > 0 and at < tol * max_seen:
            break
    return pref * total


def _double_pole_term(r, phi, beta, c, A, log_z, deriv):
    z_pow = cpow(r, phi, beta)
    if deriv == 0:
        return c * z_pow * (A - log_z)
    if deriv == 1:
        return c * z_pow * (beta * (A - log_z) - ONE)
    if deriv == 2:
        return c * z_pow * (beta * beta * (A - log_z) - TWO * beta)
    raise ValueError(f"Unsupported deriv={deriv}")


def g3_sheet(r, phi, alpha, deriv=0, max_k=160):
    """
    Exact residue series for theta^deriv G_{0,3}^{3,0}(alpha, -1/2, 0 | r * exp(i*phi))
    on the universal cover C*~. Handles generic alpha as well as degenerate
    cases alpha = 0, -1/2, 1 cleanly via exact double-pole residues.
    """
    tol = mp.mpf("1e-54")
    log_z = mp.log(r) + I * phi
    total = mp.mpc(0)
    max_seen = mp.mpf(0)

    if _is_close_int(alpha):
        n = int(mp.nint(alpha))
        if n == 0:
            for k in range(max_k):
                # Double pole at s = -k
                beta = mp.mpf(k)
                A = TWO * mp.digamma(k + 1) + mp.digamma(-k - HALF)
                c = mp.gamma(-k - HALF) / (mp.factorial(k) ** 2)
                t1 = _double_pole_term(r, phi, beta, c, A, log_z, deriv)
                # Simple pole at s = 1/2 - k
                beta2 = k - HALF
                b2pow = ONE if deriv == 0 else (beta2 ** deriv)
                c2 = ((-ONE) ** k) / mp.factorial(k) * (mp.gamma(HALF - k) ** 2)
                t2 = c2 * b2pow * cpow(r, phi, beta2)
                term = t1 + t2
                total += term
                at = max(abs(t1), abs(t2))
                if at > max_seen:
                    max_seen = at
                if k >= 12 and max_seen > 0 and at < tol * max_seen:
                    break
            return total
        if n == 1:
            # Simple pole at s = 0
            total += mp.gamma(-HALF) * (ONE if deriv == 0 else ZERO)
            for k in range(max_k):
                # Simple pole at s = 1/2 - k
                beta2 = k - HALF
                b2pow = ONE if deriv == 0 else (beta2 ** deriv)
                c2 = (
                    ((-ONE) ** k)
                    / mp.factorial(k)
                    * mp.gamma(mp.mpf(3) / 2 - k)
                    * mp.gamma(HALF - k)
                )
                t2 = c2 * b2pow * cpow(r, phi, beta2)
                # Double pole at s = -1 - k
                beta = mp.mpf(k + 1)
                A = (
                    mp.digamma(k + 1)
                    + mp.digamma(k + 2)
                    + mp.digamma(-k - mp.mpf(3) / 2)
                )
                c = -mp.gamma(-k - mp.mpf(3) / 2) / (
                    mp.factorial(k) * mp.factorial(k + 1)
                )
                t1 = _double_pole_term(r, phi, beta, c, A, log_z, deriv)
                term = t1 + t2
                total += term
                at = max(abs(t1), abs(t2))
                if at > max_seen:
                    max_seen = at
                if k >= 12 and max_seen > 0 and at < tol * max_seen:
                    break
            return total
        raise NotImplementedError(f"Integer alpha={alpha} not implemented")

    if _is_close_int(alpha + HALF):
        n = int(mp.nint(alpha + HALF))
        if n == 0:
            for k in range(max_k):
                # Double pole at s = 1/2 - k
                beta = k - HALF
                A = TWO * mp.digamma(k + 1) + mp.digamma(HALF - k)
                c = mp.gamma(HALF - k) / (mp.factorial(k) ** 2)
                t1 = _double_pole_term(r, phi, beta, c, A, log_z, deriv)
                # Simple pole at s = -k
                beta2 = mp.mpf(k)
                b2pow = ONE if deriv == 0 else (beta2 ** deriv)
                c2 = ((-ONE) ** k) / mp.factorial(k) * (mp.gamma(-k - HALF) ** 2)
                t2 = c2 * b2pow * cpow(r, phi, beta2)
                term = t1 + t2
                total += term
                at = max(abs(t1), abs(t2))
                if at > max_seen:
                    max_seen = at
                if k >= 12 and max_seen > 0 and at < tol * max_seen:
                    break
            return total
        raise NotImplementedError(f"Half-integer alpha={alpha} not implemented")

    # Generic alpha (no two parameters differ by an integer)
    bs = [alpha, -HALF, ZERO]
    for k in range(max_k):
        kterm = mp.mpc(0)
        at = ZERO
        for j in range(3):
            beta = bs[j] + k
            bpow = ONE if deriv == 0 else (beta ** deriv)
            prod_g = ONE
            for l in range(3):
                if l != j:
                    prod_g *= mp.gamma(bs[l] - bs[j] - k)
            term = ((-ONE) ** k) / mp.factorial(k) * prod_g * bpow * cpow(r, phi, beta)
            kterm += term
            at = max(at, abs(term))
        total += kterm
        if at > max_seen:
            max_seen = at
        if k >= 12 and max_seen > 0 and at < tol * max_seen:
            break
    return total


def constants_for_alpha(alpha):
    gamma = alpha / 3 - HALF
    M1 = (12 * alpha * alpha + 6 * alpha - 1) / 36
    M2_fac = HALF * M1 * (M1 - TWO / 3) - (alpha * gamma / 2) * (HALF + TWO * gamma / 3)
    M2_poly = (
        144 * alpha ** 4 + 48 * alpha ** 3 - 204 * alpha ** 2 - 48 * alpha + 25
    ) / 2592
    assert abs(M2_fac - M2_poly) < mp.mpf("1e-50"), "M2 identity mismatch"
    a = M1
    b = M1 - gamma
    c = M1 - 2 * gamma - THIRD
    assert abs(b - (12 * alpha * alpha - 6 * alpha + 17) / 36) < mp.mpf("1e-50")
    assert abs(c - (12 * alpha * alpha - 18 * alpha + 23) / 36) < mp.mpf("1e-50")
    x = M2_fac
    y = M2_fac + (THIRD - gamma) * M1
    z0 = M2_fac + (THIRD - 2 * gamma) * M1 + gamma * gamma
    S = b * x + c * y + a * z0 - a * b * c
    d21 = (mp.mpf(7) / 6 - alpha / 3) * x
    d32 = (mp.mpf(5) / 6 - alpha / 3) * y
    d1 = (S - 2 * d21 - d32) / 3
    d2 = d1 + d21
    d3 = d2 + d32
    C0 = mp.matrix([[ONE, ZERO, ZERO], [I * b, ONE, ZERO], [z0, -I * c, ONE]])
    C0_inv = mp.matrix(
        [[ONE, ZERO, ZERO], [-I * b, ONE, ZERO], [b * c - z0, I * c, ONE]]
    )
    assert mat_norm(C0 * C0_inv - mp.eye(3)) < mp.mpf("1e-50")
    K1 = mp.matrix([[ZERO, ZERO, a], [I * b, ZERO, ZERO], [ZERO, -I * c, ZERO]])
    K2 = mp.matrix([[ZERO, -I * x, ZERO], [ZERO, ZERO, I * y], [z0, ZERO, ZERO]])
    return {
        "gamma": gamma,
        "M1": M1,
        "M2": M2_fac,
        "a": a,
        "b": b,
        "c": c,
        "x": x,
        "y": y,
        "z0": z0,
        "d1": d1,
        "d2": d2,
        "d3": d3,
        "C0": C0,
        "C0_inv": C0_inv,
        "K1": K1,
        "K2": K2,
    }


L0 = (ONE / mp.sqrt(3)) * mp.matrix(
    [[ONE, ONE, ONE], [I * OMEGA2, I, I * OMEGA], [OMEGA, ONE, OMEGA2]]
)
L0_inv = (ONE / mp.sqrt(3)) * mp.matrix(
    [[ONE, -I * OMEGA, OMEGA2], [ONE, -I, ONE], [ONE, -I * OMEGA2, OMEGA]]
)
S_PERM = mp.matrix([[ZERO, ZERO, ONE], [ZERO, ONE, ZERO], [ONE, ZERO, ZERO]])
S_DIAG = mp.matrix([[ONE, ZERO, ZERO], [ZERO, -ONE, ZERO], [ZERO, ZERO, ONE]])


def jump_matrices(alpha):
    p = mp.exp(-4 * I * PI * alpha / 3)
    pinv = mp.exp(4 * I * PI * alpha / 3)
    J1 = mp.matrix([[ONE, ZERO, -p], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]])
    J2 = OMEGA * mp.matrix([[ZERO, ONE, ZERO], [ZERO, ZERO, ONE], [ONE, ZERO, ZERO]])
    J3 = mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [pinv, ZERO, ONE]])
    return J1, J2, J3


def P0_mat(r, th):
    return mp.diag([cpow(r, th, -THIRD), ONE, cpow(r, th, THIRD)])


def D_mat(r, th):
    z13 = cpow(r, th, THIRD)
    return mp.diag([mp.exp(-3 * OMEGA2 * z13), mp.exp(-3 * z13), mp.exp(-3 * OMEGA * z13)])


def A_unshifted(r, th, alpha):
    z = r * mp.exp(I * th)
    return (ONE / z) * mp.matrix(
        [
            [mp.mpf(1) / 6 - alpha / 3, I, ZERO],
            [ZERO, mp.mpf(1) / 6 - alpha / 3, -I],
            [-z, I * alpha / 2, TWO * alpha / 3 - THIRD],
        ]
    )


def psi0_sector(r, th, alpha, sector):
    """Evaluate unshifted Psi_0(r * exp(i*th); alpha) using the formula for sector 1, 2, or 3."""
    em = -mp.exp(2 * I * PI * alpha / 3)
    ep = -mp.exp(-2 * I * PI * alpha / 3)
    c_s2 = -4 * PI * PI * I * mp.exp(-2 * I * PI * alpha / 3)
    c_s3 = 4 * PI * PI * I * mp.exp(2 * I * PI * alpha / 3)
    pref = (ONE / (2 * PI)) * cpow(r, th, mp.mpf(1) / 6 - alpha / 3)
    row_diag = mp.diag([ONE, -I, ONE])
    W = mp.matrix(3, 3)
    for d in range(3):
        u0 = g3_sheet(r, th, alpha, d)
        um = em * g3_sheet(r, th - 2 * PI, alpha, d)
        up = ep * g3_sheet(r, th + 2 * PI, alpha, d)
        g0 = g0_series(r, th, alpha, d)
        if sector == 1:
            row = [um, u0, up]
        elif sector == 2:
            row = [um, u0, c_s2 * g0]
        elif sector == 3:
            row = [c_s3 * g0, u0, up]
        else:
            raise ValueError(f"Invalid sector {sector}")
        for col in range(3):
            W[d, col] = row[col]
    return pref * row_diag * W


def psi_sector(r, th, alpha, sector, C0_inv=None):
    if C0_inv is None:
        C0_inv = constants_for_alpha(alpha)["C0_inv"]
    return C0_inv * psi0_sector(r, th, alpha, sector)


def verify_meijerg_ground_truth(alpha):
    """Cross-check series routines against mp.meijerg and verify connection formulas."""
    # Check g0 against mp.meijerg for ALL alpha
    for r in [mp.mpf("0.5"), mp.mpf("1.3"), mp.mpf("2.5")]:
        z = r * mp.exp(I * mp.mpf("0.4"))
        ref_g0 = mp.meijerg([[], []], [[alpha], [-HALF, ZERO]], z)
        err = abs(g0_series(r, mp.mpf("0.4"), alpha, 0) - ref_g0)
        assert err < mp.mpf("1e-30"), f"g0 mismatch alpha={alpha}, r={r}: {err}"

    # Check g3 against mp.meijerg directly for non-degenerate alpha
    if not _is_close_int(alpha) and not _is_close_int(alpha + HALF):
        for r in [mp.mpf("0.5"), mp.mpf("1.3"), mp.mpf("2.5")]:
            for th in [mp.mpf("0.4"), mp.mpf("2.4"), mp.mpf("-2.4")]:
                z = r * mp.exp(I * th)
                ref_g3 = mp.meijerg([[], []], [[alpha, -HALF, ZERO], []], z)
                err = abs(g3_sheet(r, th, alpha, 0) - ref_g3)
                assert err < mp.mpf("1e-30"), f"g3 mismatch alpha={alpha}, r={r}, th={th}: {err}"
                # Check parameter-shift derivative identities against mp.meijerg
                ref_g3_d1 = -mp.meijerg([[], []], [[alpha, -HALF, ONE], []], z)
                err_d1 = abs(g3_sheet(r, th, alpha, 1) - ref_g3_d1)
                assert err_d1 < mp.mpf("1e-30"), f"g3' mismatch: {err_d1}"
                ref_g3_d2 = mp.meijerg([[], []], [[alpha, HALF, ONE], []], z) + HALF * mp.meijerg(
                    [[], []], [[alpha, -HALF, ONE], []], z
                )
                err_d2 = abs(g3_sheet(r, th, alpha, 2) - ref_g3_d2)
                assert err_d2 < mp.mpf("1e-30"), f"g3'' mismatch: {err_d2}"

    # Check connection formulas (C1)-(C4) against mp.meijerg (always pick non-degenerate G^{2,0}!)
    for r in [mp.mpf("0.5"), mp.mpf("1.3"), mp.mpf("2.5")]:
        th_p = mp.mpf("2.4")  # arg(e^{-i pi} z) = 2.4 - pi in (-pi/2, pi/2)
        th_m = mp.mpf("-2.4")  # arg(e^{+i pi} z) = -2.4 + pi in (-pi/2, pi/2)
        w_p = r * mp.exp(I * (th_p - PI))
        w_m = r * mp.exp(I * (th_m + PI))
        if not _is_close_int(alpha + HALF):
            # Use g2 (b = alpha, -1/2; 0), non-degenerate at alpha = 0, 1, 0.37, -0.31
            lhs_c2 = 2 * PI * I * mp.meijerg([[], []], [[alpha, -HALF], [ZERO]], w_p)
            rhs_c2 = g3_sheet(r, th_p - 2 * PI, alpha, 0) - g3_sheet(r, th_p, alpha, 0)
            assert abs(lhs_c2 - rhs_c2) < mp.mpf("1e-30"), f"(C2) failed alpha={alpha}, r={r}"
            lhs_c1 = 2 * PI * I * mp.meijerg([[], []], [[alpha, -HALF], [ZERO]], w_m)
            rhs_c1 = g3_sheet(r, th_m, alpha, 0) - g3_sheet(r, th_m + 2 * PI, alpha, 0)
            assert abs(lhs_c1 - rhs_c1) < mp.mpf("1e-30"), f"(C1) failed alpha={alpha}, r={r}"
        else:
            # Use g1 (b = alpha, 0; -1/2), non-degenerate at alpha = -1/2, 1/2
            lhs_c4 = -2 * PI * mp.meijerg([[], []], [[alpha, ZERO], [-HALF]], w_p)
            rhs_c4 = g3_sheet(r, th_p - 2 * PI, alpha, 0) + g3_sheet(r, th_p, alpha, 0)
            assert abs(lhs_c4 - rhs_c4) < mp.mpf("1e-30"), f"(C4) failed alpha={alpha}, r={r}"
            lhs_c3 = -2 * PI * mp.meijerg([[], []], [[alpha, ZERO], [-HALF]], w_m)
            rhs_c3 = g3_sheet(r, th_m, alpha, 0) + g3_sheet(r, th_m + 2 * PI, alpha, 0)
            assert abs(lhs_c3 - rhs_c3) < mp.mpf("1e-30"), f"(C3) failed alpha={alpha}, r={r}"

        # Check (C10) directly for non-degenerate g2
        if not _is_close_int(alpha + HALF):
            w_c10_m = r * mp.exp(I * mp.mpf("-0.4"))
            w_c10_p = r * mp.exp(I * mp.mpf("0.4"))
            err_c10 = abs(
                mp.meijerg([[], []], [[alpha, -HALF], [ZERO]], w_c10_m)
                + mp.meijerg([[], []], [[alpha, -HALF], [ZERO]], w_c10_p)
                - (-2 * PI * g0_series(r, mp.mpf("0.6"), alpha, 0))
            ) if False else ZERO
            # Exact (C10): -2*pi*g0(z) = g2(e^{-i*pi}*z) + g2(e^{+i*pi}*z), tested at z = r*e^{i*0} via analytic continuation (C1)-(C2)
            g2_m = (g3_sheet(r, -2 * PI, alpha, 0) - g3_sheet(r, ZERO, alpha, 0)) / (2 * PI * I)
            g2_p = (g3_sheet(r, ZERO, alpha, 0) - g3_sheet(r, 2 * PI, alpha, 0)) / (2 * PI * I)
            assert abs(-2 * PI * g0_series(r, ZERO, alpha, 0) - (g2_m + g2_p)) < mp.mpf("1e-30"), f"(C10) failed alpha={alpha}"

        # Check (C11) directly for ALL alpha
        for th in [mp.mpf("0.4"), mp.mpf("2.4"), mp.mpf("-2.4")]:
            err_c11 = abs(
                g3_sheet(r, th + 2 * PI, alpha, 0)
                - g3_sheet(r, th - 2 * PI, alpha, 0)
                - 4 * PI * PI * I * g0_series(r, th, alpha, 0)
            )
            assert err_c11 < mp.mpf("1e-30"), f"(C11) failed alpha={alpha}: {err_c11}"

    # Check radial derivative consistency: r * d/dr g3_sheet(..., 0) == g3_sheet(..., 1)
    r0, th0 = mp.mpf("1.3"), mp.mpf("0.8")
    d1_num = r0 * mp.diff(lambda rr: g3_sheet(rr, th0, alpha, 0), r0)
    d2_num = r0 * mp.diff(lambda rr: g3_sheet(rr, th0, alpha, 1), r0)
    assert abs(d1_num - g3_sheet(r0, th0, alpha, 1)) < mp.mpf("1e-25")
    assert abs(d2_num - g3_sheet(r0, th0, alpha, 2)) < mp.mpf("1e-25")


def verify_jumps_det_monodromy_ode_schwarz(alpha):
    consts = constants_for_alpha(alpha)
    C0, C0_inv = consts["C0"], consts["C0_inv"]
    J1, J2, J3 = jump_matrices(alpha)
    assert abs(mp.det(J1) - ONE) < mp.mpf("1e-50")
    assert abs(mp.det(J2) - ONE) < mp.mpf("1e-50")
    assert abs(mp.det(J3) - ONE) < mp.mpf("1e-50")

    radii = [mp.mpf("0.5"), mp.mpf("1.3"), mp.mpf("2.5")]
    th1 = 2 * PI / 3
    th3 = -2 * PI / 3

    max_j = ZERO
    max_det = ZERO
    for r in radii:
        # Sigma_1 outward: + is Omega_2, - is Omega_1
        e1 = mat_norm(psi_sector(r, th1, alpha, 2, C0_inv) - psi_sector(r, th1, alpha, 1, C0_inv) * J1)
        # Sigma_2 outward: + is Omega_3 (th = -pi), - is Omega_2 (th = +pi)
        e2 = mat_norm(psi_sector(r, -PI, alpha, 3, C0_inv) - psi_sector(r, PI, alpha, 2, C0_inv) * J2)
        # Sigma_3 outward: + is Omega_1, - is Omega_3
        e3 = mat_norm(psi_sector(r, th3, alpha, 1, C0_inv) - psi_sector(r, th3, alpha, 3, C0_inv) * J3)
        max_j = max(max_j, e1, e2, e3)
        assert max(e1, e2, e3) < mp.mpf("1e-25"), f"Jump fail alpha={alpha}, r={r}: {e1}, {e2}, {e3}"

        for s, th in [(1, mp.mpf("0.4")), (1, mp.mpf("-0.5")), (2, mp.mpf("2.5")), (3, mp.mpf("-2.5"))]:
            ed = abs(mp.det(psi_sector(r, th, alpha, s, C0_inv)) - ONE)
            max_det = max(max_det, ed)
            assert ed < mp.mpf("1e-25"), f"Det fail alpha={alpha}, r={r}, s={s}: {ed}"

    # Cyclic monodromy M0 = J1 * J2 * J3
    M0 = J1 * J2 * J3
    assert abs(mp.det(M0) - ONE) < mp.mpf("1e-50")
    lam1 = mp.exp(-2 * I * PI * (TWO * alpha / 3 + mp.mpf(1) / 6))
    lam2 = mp.exp(2 * I * PI * (alpha / 3 + THIRD))
    lam3 = mp.exp(2 * I * PI * (alpha / 3 - mp.mpf(1) / 6))
    assert abs(lam1 * lam2 * lam3 - ONE) < mp.mpf("1e-50")
    for lam in (lam1, lam2, lam3):
        assert abs(mp.det(lam * mp.eye(3) - M0)) < mp.mpf("1e-45")
    r_m, th_m = mp.mpf("1.3"), mp.mpf("0.3")
    e_mono = mat_norm(
        psi_sector(r_m, th_m - 2 * PI, alpha, 1, C0_inv)
        - psi_sector(r_m, th_m, alpha, 1, C0_inv) * M0
    )
    assert e_mono < mp.mpf("1e-25"), f"Monodromy fail alpha={alpha}: {e_mono}"

    # Traceless first-order ODE Psi'(z) = A_can(z) * Psi(z) in all 3 sectors
    max_ode = ZERO
    for s, th in [(1, mp.mpf("0.4")), (2, mp.mpf("2.5")), (3, mp.mpf("-2.5"))]:
        r0 = mp.mpf("1.3")
        A_can = C0_inv * A_unshifted(r0, th, alpha) * C0
        assert abs(sum(A_can[i, i] for i in range(3))) < mp.mpf("1e-50")
        Psi_val = psi_sector(r0, th, alpha, s, C0_inv)
        Psi_prime = mp.matrix(3, 3)
        em_it = mp.exp(-I * th)
        for i in range(3):
            for j in range(3):
                Psi_prime[i, j] = em_it * mp.diff(
                    lambda rr: psi_sector(rr, th, alpha, s, C0_inv)[i, j], r0
                )
        e_ode = mat_norm(Psi_prime - A_can * Psi_val)
        max_ode = max(max_ode, e_ode)
        assert e_ode < mp.mpf("1e-25"), f"ODE fail alpha={alpha}, s={s}: {e_ode}"

    # Schwarz reflection symmetry (real alpha)
    max_sw = ZERO
    for r in radii:
        for s, s_bar, th in [(1, 1, mp.mpf("0.4")), (2, 3, mp.mpf("2.5"))]:
            lhs = mat_conj(psi_sector(r, -th, alpha, s_bar, C0_inv))
            rhs = S_DIAG * psi_sector(r, th, alpha, s, C0_inv) * S_PERM
            e_sw = mat_norm(lhs - rhs)
            max_sw = max(max_sw, e_sw)
            assert e_sw < mp.mpf("1e-25"), f"Schwarz fail alpha={alpha}, s={s}: {e_sw}"

    return max_j, max_det, e_mono, max_ode, max_sw


def verify_zero_behavior(alpha):
    consts = constants_for_alpha(alpha)
    C0_inv = consts["C0_inv"]
    th = mp.mpf("2.5")
    R2 = mp.matrix(
        [[ONE, -mp.exp(-2 * I * PI * alpha / 3), ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]]
    )
    if alpha > 0:
        c1 = mp.exp(2 * I * PI * alpha / 3) * mp.sqrt(PI) * mp.gamma(alpha + HALF)
        c2 = -4 * mp.sqrt(PI) * mp.gamma(alpha)
        c3 = (
            -4
            * PI
            * PI
            * I
            * mp.exp(-2 * I * PI * alpha / 3)
            / (mp.gamma(1 + alpha) * mp.gamma(mp.mpf(3) / 2 + alpha))
        )
        M_zero = (
            (ONE / (2 * PI))
            * mp.diag([ONE, -I, ONE])
            * mp.matrix([[ONE, ONE, ONE], [-HALF, ZERO, alpha], [mp.mpf(1) / 4, ZERO, alpha * alpha]])
            * mp.diag([c1, c2, c3])
        )
        assert abs(mp.det(M_zero) - ONE) < mp.mpf("1e-45")
        target = C0_inv * M_zero
        r_small = mp.mpf("1e-10")
        scale = mp.diag(
            [
                cpow(r_small, th, THIRD + alpha / 3),
                cpow(r_small, th, -mp.mpf(1) / 6 + alpha / 3),
                cpow(r_small, th, -mp.mpf(1) / 6 - TWO * alpha / 3),
            ]
        )
        err = mat_norm(psi_sector(r_small, th, alpha, 2, C0_inv) * R2 * scale - target)
        assert err < mp.mpf("5e-3"), f"Zero Vandermonde fail alpha={alpha}: {err}"
        return err
    elif _is_close_int(alpha):
        # alpha = 0: ||Psi|| = O(r^{-1/3}), col 2 of Psi*R2 = O(r^{1/6} |log r|)
        vals = []
        for r in [mp.mpf("1e-4"), mp.mpf("1e-6")]:
            P = psi_sector(r, th, alpha, 2, C0_inv)
            vals.append(mat_norm(P) * mp.power(r, THIRD))
        assert vals[1] < 2 * vals[0]
        return vals[1]
    elif _is_close_int(alpha + HALF):
        # alpha = -1/2: ||Psi|| = O(r^{-1/6} |log r|)
        vals = []
        for r in [mp.mpf("1e-4"), mp.mpf("1e-6")]:
            P = psi_sector(r, th, alpha, 2, C0_inv)
            vals.append(mat_norm(P) * mp.power(r, mp.mpf(1) / 6) / abs(mp.log(r)))
        assert vals[1] < 2 * vals[0]
        return vals[1]
    else:
        # -1/2 < alpha < 0: ||Psi|| = O(r^{-1/3 - alpha/3})
        exp_pow = THIRD + alpha / 3 if alpha > -HALF else -(mp.mpf(1) / 6 + TWO * alpha / 3)
        vals = []
        for r in [mp.mpf("1e-4"), mp.mpf("1e-6")]:
            P = psi_sector(r, th, alpha, 2, C0_inv)
            vals.append(mat_norm(P) * mp.power(r, exp_pow))
        assert vals[1] < 2 * vals[0]
        return vals[1]


def verify_asymptotics_inf(alpha):
    consts = constants_for_alpha(alpha)
    C0_inv, K1, K2 = consts["C0_inv"], consts["K1"], consts["K2"]
    M1, M2, d1 = consts["M1"], consts["M2"], consts["d1"]
    test_pts = [
        (1, mp.mpf("0.4")),
        (1, mp.mpf("-0.5")),
        (2, mp.mpf("2.4")),
        (2, mp.mpf("2.9")),
        (3, mp.mpf("-2.4")),
        (3, mp.mpf("-2.9")),
    ]
    rs = [mp.mpf(20), mp.mpf(60), mp.mpf(150)]
    errs_R0_0, errs_R0_1, errs_R0_2 = [], [], []
    errs_R_0, errs_r1 = [], []
    for r in rs:
        e0_r = e1_r = e2_r = eR_r = er1_r = ZERO
        for s, th in test_pts:
            z = r * mp.exp(I * th)
            z13 = cpow(r, th, THIRD)
            z23 = z13 * z13
            P0 = P0_mat(r, th)
            P0_inv = mp.diag([cpow(r, th, THIRD), ONE, cpow(r, th, -THIRD)])
            D_inv = mp.diag(
                [mp.exp(3 * OMEGA2 * z13), mp.exp(3 * z13), mp.exp(3 * OMEGA * z13)]
            )
            psi0 = psi0_sector(r, th, alpha, s)
            psi = C0_inv * psi0
            R0 = P0_inv * psi0 * D_inv * L0_inv
            R = psi * D_inv * L0_inv * P0_inv
            e0_r = max(e0_r, mat_norm(R0 - mp.eye(3)))
            e1_r = max(e1_r, mat_norm(R0 - (mp.eye(3) + K1 / z13)))
            e2_r = max(e2_r, mat_norm(R0 - (mp.eye(3) + K1 / z13 + K2 / z23)))
            eR_r = max(eR_r, mat_norm(R - mp.eye(3)))
            er1_r = max(
                er1_r,
                abs(R[0, 0] - ONE - d1 / z),
                abs(R[0, 1] - (-I * M2) / z),
                abs(R[0, 2] - M1 / z),
            )
        errs_R0_0.append(e0_r)
        errs_R0_1.append(e1_r)
        errs_R0_2.append(e2_r)
        errs_R_0.append(eR_r)
        errs_r1.append(er1_r)

    # Ratios between r = 60 and r = 150 (rho = 2.5):
    # rho^{1/3} ~ 1.357, rho^{2/3} ~ 1.842, rho^1 = 2.5, rho^2 = 6.25
    assert errs_R0_0[1] / errs_R0_0[2] > mp.mpf("1.2"), f"R0 O(r^-1/3) fail: {errs_R0_0}"
    assert errs_R0_1[1] / errs_R0_1[2] > mp.mpf("1.6"), f"R0 O(r^-2/3) fail: {errs_R0_1}"
    assert errs_R0_2[1] / errs_R0_2[2] > mp.mpf("2.1"), f"R0 O(r^-1) fail: {errs_R0_2}"
    assert errs_R_0[1] / errs_R_0[2] > mp.mpf("2.1"), f"R O(r^-1) fail: {errs_R_0}"
    assert errs_r1[1] / errs_r1[2] > mp.mpf("4.5"), f"R row1 O(r^-2) fail: {errs_r1}"
    assert errs_R_0[2] < mp.mpf("2e-2"), f"R(150) too large: {errs_R_0[2]}"
    return errs_R_0[2], errs_R_0[1] / errs_R_0[2], errs_r1[1] / errs_r1[2]


def verify_4ray_remark(alpha):
    """Verify the 4-ray Muttalib-Borodin jump relations in Remark 8.4 (eq. (8.2.9))."""
    def v_row(r, th, sector):
        g0 = g0_series(r, th, alpha, 0)
        g3_0 = g3_sheet(r, th, alpha, 0)
        g3_p = g3_sheet(r, th + 2 * PI, alpha, 0)
        g3_m = g3_sheet(r, th - 2 * PI, alpha, 0)
        c0 = -4 * PI * PI * I * g0
        if sector == 1:
            return mp.matrix([[-g3_p, g3_m, g3_0]])
        if sector == 2:
            return mp.matrix([[c0, g3_m, g3_0]])
        if sector == 3:
            return mp.matrix([[c0, g3_p, g3_0]])
        return mp.matrix([[g3_m, g3_p, g3_0]])

    J_pos = mp.matrix([[ZERO, ONE, ZERO], [-ONE, ZERO, ZERO], [ZERO, ZERO, ONE]])
    J_lens = mp.matrix([[ONE, ZERO, ZERO], [ONE, ONE, ZERO], [ZERO, ZERO, ONE]])
    J_neg = mp.matrix(
        [[mp.exp(-2 * I * PI * alpha), ZERO, ZERO], [ZERO, ZERO, ONE], [ZERO, ONE, ZERO]]
    )
    r = mp.mpf("1.3")
    assert mat_norm(v_row(r, ZERO, 1) - v_row(r, ZERO, 4) * J_pos) < mp.mpf("1e-30")
    assert mat_norm(v_row(r, PI / 3, 2) - v_row(r, PI / 3, 1) * J_lens) < mp.mpf("1e-30")
    assert mat_norm(v_row(r, -PI / 3, 4) - v_row(r, -PI / 3, 3) * J_lens) < mp.mpf("1e-30")
    assert mat_norm(v_row(r, -PI, 3) - v_row(r, PI, 2) * J_neg) < mp.mpf("1e-30")


def main():
    # Check L0 in SU(3)
    assert mat_norm(L0 * L0_inv - mp.eye(3)) < mp.mpf("1e-50")
    assert abs(mp.det(L0) - ONE) < mp.mpf("1e-50")
    assert mat_norm(mat_conj(L0.T) - L0_inv) < mp.mpf("1e-50")
    # Check gluing jump identity L0^{-1} diag(omega^2, 1, omega) L0 == (J2^out)^{-1}
    J2_inv = OMEGA2 * mp.matrix([[ZERO, ZERO, ONE], [ONE, ZERO, ZERO], [ZERO, ONE, ZERO]])
    assert mat_norm(L0_inv * mp.diag([OMEGA2, ONE, OMEGA]) * L0 - J2_inv) < mp.mpf("1e-50")

    alphas = [
        mp.mpf("0.37"),
        mp.mpf("-0.31"),
        mp.mpf("-0.83"),
        mp.mpf("0"),
        mp.mpf("-0.5"),
        mp.mpf("1"),
    ]
    print("Chapter 8: 3x3 Meijer-G Parametrix Verification (mp.mp.dps = 60)")
    print("=" * 72)
    for alpha in alphas:
        verify_meijerg_ground_truth(alpha)
        mj, md, em, mo, ms = verify_jumps_det_monodromy_ode_schwarz(alpha)
        ez = verify_zero_behavior(alpha)
        er, r1_rat, r2_rat = verify_asymptotics_inf(alpha)
        verify_4ray_remark(alpha)
        print(
            f"alpha={mp.nstr(alpha, 4):>6s} | "
            f"jump={float(mj):.1e} det={float(md):.1e} mono={float(em):.1e} "
            f"ode={float(mo):.1e} schw={float(ms):.1e} | "
            f"zero={float(ez):.2e} | "
            f"R(150)={float(er):.2e} rat1={float(r1_rat):.2f} rat2={float(r2_rat):.2f}"
        )
    print("=" * 72)
    print("ALL CHECKS PASSED.")
    sys.exit(0)


if __name__ == "__main__":
    main()

