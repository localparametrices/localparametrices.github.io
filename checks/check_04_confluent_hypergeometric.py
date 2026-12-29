#!/usr/bin/env python3
"""High-precision verification for Chapter 4: Confluent Hypergeometric Parametrix.

Verifies Model RHP 4.1 and Theorem 4.4 across four main parameter regimes
(generic Re(alpha) > 0, negative Re(alpha) in (-1/2, 0), pure jump alpha = 0,
and pure root beta = 0), plus the trivial case alpha = beta = 0:
  1. All 8 outward jump conditions at r in [0.5, 1.4, 2.6] (error < 1e-24).
  2. Unit determinant |det Psi(z) - 1| < 1e-24 in all 8 sectors.
  3. Exact cyclic jump product J_2 ... J_8 J_1 (and Tr = 2 cos(2 pi alpha), det = 1).
  4. Uniform large-z asymptotic expansion incl. exact O(z^-1) matrix Psi_1(alpha, beta)
     at r in [20, 45, 90] in all 8 sectors (checking r^2 * error stabilizes).
  5. Traceless linear ODE Psi'(z) = (-i/2 sigma_3 + A_0/z) Psi(z) with Tr A = 0.
  6. Exact involution symmetry Psi(-z; alpha, beta) = sigma_1 Psi(z; alpha, -beta) sigma_3.
  7. Exact Kummer 1F1 representation of column 1 in sectors 2, 3, 6, 7.
  8. Exact pure-root (beta = 0) reduction to modified Bessel functions K_{alpha +/- 1/2}.
  9. Small-z scaling checks in all three regimes (Re alpha > 0, alpha = 0 log, Re alpha < 0).
 10. Equivalent 6-ray reductions (Remark 4.3).

Requires: mpmath
"""

import sys
import mpmath as mp

mp.mp.dps = 60

I_UNIT = mp.mpc(0, 1)
EYE2 = mp.matrix([[1, 0], [0, 1]])
SIGMA1 = mp.matrix([[0, 1], [1, 0]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])
R0 = mp.matrix([[0, -1], [1, 0]])


def diag2(d):
    return mp.matrix([[d, 0], [0, 1 / d]])


def low(c):
    return mp.matrix([[1, 0], [c, 1]])


def det2(m):
    return m[0, 0] * m[1, 1] - m[0, 1] * m[1, 0]


def inv2(m):
    d = det2(m)
    return mp.matrix([[m[1, 1] / d, -m[0, 1] / d], [-m[1, 0] / d, m[0, 0] / d]])


def frob(m):
    return mp.sqrt(sum(abs(m[i, j]) ** 2 for i in range(2) for j in range(2)))


def c12(alpha, beta):
    return -mp.gamma(1 + alpha - beta) * mp.rgamma(alpha + beta)


def c21(alpha, beta):
    return -mp.gamma(1 + alpha + beta) * mp.rgamma(alpha - beta)


def psi1_exact(alpha, beta):
    d = -I_UNIT * (alpha ** 2 - beta ** 2)
    return mp.matrix([
        [d, I_UNIT * c12(alpha, beta)],
        [-I_UNIT * c21(alpha, beta), -d],
    ])


def a0_exact(alpha, beta):
    return mp.matrix([
        [-beta, -c12(alpha, beta)],
        [-c21(alpha, beta), beta],
    ])


def H_R(z, alpha, beta):
    """Fundamental solution on Re(z) > 0 (principal branches)."""
    z_a = mp.exp(alpha * mp.log(z))
    ph1 = mp.exp(I_UNIT * mp.pi * (alpha + beta) / 2)
    ph2 = mp.exp(-I_UNIT * mp.pi * (alpha - beta) / 2)
    em = mp.exp(-I_UNIT * z / 2)
    ep = mp.exp(I_UNIT * z / 2)
    iz = I_UNIT * z
    miz = -I_UNIT * z
    b = 1 + 2 * alpha
    k12 = c12(alpha, beta)
    k21 = c21(alpha, beta)
    return mp.matrix([
        [z_a * ph1 * mp.hyperu(alpha + beta, b, iz) * em,
         k12 * z_a * ph2 * mp.hyperu(1 + alpha - beta, b, miz) * ep],
        [k21 * z_a * ph1 * mp.hyperu(1 + alpha + beta, b, iz) * em,
         z_a * ph2 * mp.hyperu(alpha - beta, b, miz) * ep],
    ])


def H_L(z, alpha, beta):
    """Fundamental solution on Re(z) < 0 via sigma_1 H_R(-z; alpha, -beta) sigma_1."""
    return SIGMA1 * H_R(-z, alpha, -beta) * SIGMA1


def psi_sector(z, sec, alpha, beta):
    """Exact solution Psi(z; alpha, beta) in open sector Omega_sec (sec in 1..8)."""
    eip = mp.exp(I_UNIT * mp.pi * beta)
    eim = mp.exp(-I_UNIT * mp.pi * beta)
    d_apb = diag2(mp.exp(I_UNIT * mp.pi * (alpha + beta) / 2))
    d_mapb = diag2(mp.exp(-I_UNIT * mp.pi * (alpha + beta) / 2))
    d_amb = diag2(mp.exp(I_UNIT * mp.pi * (alpha - beta) / 2))
    d_bma = diag2(mp.exp(I_UNIT * mp.pi * (beta - alpha) / 2))

    if sec == 1:
        return H_R(z, alpha, beta) * d_apb
    if sec == 2:
        return H_R(z, alpha, beta) * d_apb * low(eip)
    if sec == 3:
        return H_L(z, alpha, beta) * d_mapb * low(eim)
    if sec == 4:
        return H_L(z, alpha, beta) * d_mapb
    if sec == 5:
        return H_L(z, alpha, beta) * R0 * d_amb
    if sec == 6:
        return H_L(z, alpha, beta) * R0 * d_amb * low(-eim)
    if sec == 7:
        return H_R(z, alpha, beta) * R0 * d_bma * low(-eip)
    if sec == 8:
        return H_R(z, alpha, beta) * R0 * d_bma
    raise ValueError(f"Invalid sector {sec}")


def M_sector(sec, alpha, beta):
    """Constant right asymptotic matrix M_sec."""
    if sec in (1, 2):
        return diag2(mp.exp(I_UNIT * mp.pi * (alpha + beta) / 2))
    if sec in (3, 4):
        return diag2(mp.exp(I_UNIT * mp.pi * (beta - alpha) / 2))
    if sec in (5, 6):
        return R0 * diag2(mp.exp(I_UNIT * mp.pi * (alpha + beta) / 2))
    if sec in (7, 8):
        return R0 * diag2(mp.exp(I_UNIT * mp.pi * (beta - alpha) / 2))
    raise ValueError(f"Invalid sector {sec}")


def jump_matrix(k, alpha, beta):
    """Outward jump matrix J_k = Psi_-^{-1} Psi_+ on ray Sigma_k (k in 1..8)."""
    eip = mp.exp(I_UNIT * mp.pi * beta)
    eim = mp.exp(-I_UNIT * mp.pi * beta)
    if k in (1, 7):
        return low(eip)
    if k in (3, 5):
        return low(-eim)
    if k in (2, 6):
        return diag2(mp.exp(-I_UNIT * mp.pi * alpha))
    if k == 4:
        return mp.matrix([[0, -eip], [eim, 0]])
    if k == 8:
        return mp.matrix([[0, eim], [-eip, 0]])
    raise ValueError(f"Invalid ray {k}")


def side_points(k, r, eps=mp.mpf("1e-32")):
    """Return ((z_minus, sec_minus), (z_plus, sec_plus)) across outward ray Sigma_k."""
    sec_m = k
    sec_p = (k % 8) + 1
    c = mp.cos(eps)
    s = mp.sin(eps)
    if k == 2:      # +i R+ (outward upward: - is right/Omega_2, + is left/Omega_3)
        z_m, z_p = r * mp.mpc(s, c), r * mp.mpc(-s, c)
    elif k == 4:    # R- (outward leftward: - is above/Omega_4, + is below/Omega_5)
        z_m, z_p = r * mp.mpc(-c, s), r * mp.mpc(-c, -s)
    elif k == 6:    # -i R+ (outward downward: - is left/Omega_6, + is right/Omega_7)
        z_m, z_p = r * mp.mpc(-s, -c), r * mp.mpc(s, -c)
    elif k == 8:    # R+ (outward rightward: - is below/Omega_8, + is above/Omega_1)
        z_m, z_p = r * mp.mpc(c, -s), r * mp.mpc(c, s)
    else:
        ray_angles = {
            1: mp.pi / 4,
            3: 3 * mp.pi / 4,
            5: -3 * mp.pi / 4,
            7: -mp.pi / 4,
        }
        th = ray_angles[k]
        z_m = r * mp.exp(I_UNIT * (th - eps))
        z_p = r * mp.exp(I_UNIT * (th + eps))
    return (z_m, sec_m), (z_p, sec_p)


def sector_mid_angle(sec):
    return (sec - mp.mpf("0.5")) * mp.pi / 4


def check_case(name, alpha, beta):
    print(f"\n=== Case: {name} (alpha={alpha}, beta={beta}) ===")
    tol = mp.mpf("1e-24")

    # 1. Jump conditions on all 8 outward rays at r in [0.5, 1.4, 2.6]
    max_jump = mp.mpf("0")
    for k in range(1, 9):
        J_k = jump_matrix(k, alpha, beta)
        for r_val in ("0.5", "1.4", "2.6"):
            r = mp.mpf(r_val)
            (z_m, s_m), (z_p, s_p) = side_points(k, r)
            psi_m = psi_sector(z_m, s_m, alpha, beta)
            psi_p = psi_sector(z_p, s_p, alpha, beta)
            err = frob(psi_p - psi_m * J_k)
            if err > max_jump:
                max_jump = err
    print(f"  [1] Max outward jump error (8 rays x 3 radii): {mp.nstr(max_jump, 5)}")
    assert max_jump < tol, f"Jump failed in {name}: {max_jump}"

    # 2. Determinant = 1 in all 8 sectors
    max_det = mp.mpf("0")
    for sec in range(1, 9):
        z = mp.mpf("1.4") * mp.exp(I_UNIT * sector_mid_angle(sec))
        err = abs(det2(psi_sector(z, sec, alpha, beta)) - 1)
        if err > max_det:
            max_det = err
    print(f"  [2] Max |det(Psi) - 1| (8 sectors):            {mp.nstr(max_det, 5)}")
    assert max_det < tol, f"Det failed in {name}: {max_det}"

    # 3. Cyclic product of outward jumps (inverse local monodromy around 0)
    cyc_2 = EYE2
    for k in (2, 3, 4, 5, 6, 7, 8, 1):
        cyc_2 = cyc_2 * jump_matrix(k, alpha, beta)
    cyc_2_expected = mp.matrix([
        [mp.exp(-2 * I_UNIT * mp.pi * alpha),
         -2 * I_UNIT * mp.exp(-I_UNIT * mp.pi * alpha) * mp.sin(mp.pi * (alpha + beta))],
        [0, mp.exp(2 * I_UNIT * mp.pi * alpha)],
    ])
    err_cyc = frob(cyc_2 - cyc_2_expected)
    err_tr = abs((cyc_2[0, 0] + cyc_2[1, 1]) - 2 * mp.cos(2 * mp.pi * alpha))
    err_cdet = abs(det2(cyc_2) - 1)
    print(f"  [3] Cyclic product J2..J8 J1 error:            {mp.nstr(err_cyc, 5)}")
    assert err_cyc < mp.mpf("1e-25") and err_tr < mp.mpf("1e-25") and err_cdet < mp.mpf("1e-25")
    if alpha == 0 and beta == 0:
        assert frob(cyc_2 - EYE2) < mp.mpf("1e-25")

    # 4. Uniform large-z asymptotics including exact Psi_1(alpha, beta)
    psi1 = psi1_exact(alpha, beta)
    r_list = [mp.mpf("20"), mp.mpf("45"), mp.mpf("90")]
    r2_errs = []
    for r in r_list:
        max_lead = mp.mpf("0")
        max_sub = mp.mpf("0")
        for sec in range(1, 9):
            z = r * mp.exp(I_UNIT * sector_mid_angle(sec))
            psi = psi_sector(z, sec, alpha, beta)
            M_j = M_sector(sec, alpha, beta)
            exp_p = mp.matrix([[mp.exp(I_UNIT * z / 2), 0], [0, mp.exp(-I_UNIT * z / 2)]])
            z_b = mp.matrix([[mp.exp(beta * mp.log(z)), 0], [0, mp.exp(-beta * mp.log(z))]])
            R_mat = psi * inv2(M_j) * exp_p * z_b
            max_lead = max(max_lead, frob(R_mat - EYE2))
            max_sub = max(max_sub, frob(R_mat - (EYE2 + psi1 / z)))
        r2_errs.append(r ** 2 * max_sub)
        print(f"  [4] r={mp.nstr(r, 4)}: ||R-I||={mp.nstr(max_lead, 4)}, "
              f"||R-(I+Psi1/z)||={mp.nstr(max_sub, 4)}, r^2*err={mp.nstr(r**2 * max_sub, 5)}")
        assert max_lead < mp.mpf("0.5"), f"Leading asymptotics failed at r={r}"
    # Verify O(z^-2) remainder scaling (r^2 * err stabilizes; allow small margin for trivial case)
    if not (alpha == 0 and beta == 0):
        assert r2_errs[2] < mp.mpf("1.5") * max(r2_errs[1], mp.mpf("1e-20")), (
            f"Psi_1 remainder did not scale as O(r^-2): {r2_errs}"
        )
    else:
        assert r2_errs[2] < mp.mpf("1e-30") and r2_errs[2] < r2_errs[1] < r2_errs[0]

    # 5. Traceless linear ODE Psi'(z) = (-i/2 sigma_3 + A_0/z) Psi(z)
    a0 = a0_exact(alpha, beta)
    assert abs(a0[0, 0] + a0[1, 1]) < mp.mpf("1e-35")
    for z_test, sec in ((mp.mpc("1.3", "0.5"), 1), (mp.mpc("-1.3", "-0.5"), 5)):
        psi_val = psi_sector(z_test, sec, alpha, beta)
        psi_der = mp.matrix([
            [mp.diff(lambda w, ii=i, jj=j, ss=sec: psi_sector(w, ss, alpha, beta)[ii, jj], z_test)
             for j in range(2)]
            for i in range(2)
        ])
        A_num = psi_der * inv2(psi_val)
        A_exp = -I_UNIT * mp.mpf("0.5") * SIGMA3 + a0 / z_test
        err_ode = frob(A_num - A_exp)
        err_tr_ode = abs(A_num[0, 0] + A_num[1, 1])
        print(f"  [5] ODE error (sec {sec}): {mp.nstr(err_ode, 5)}, |Tr A|={mp.nstr(err_tr_ode, 5)}")
        assert err_ode < tol and err_tr_ode < tol

    # 6. Discrete symmetry Psi(-z; alpha, beta) = sigma_1 Psi(z; alpha, -beta) sigma_3
    max_sym = mp.mpf("0")
    for sec in range(1, 9):
        z = mp.mpf("1.7") * mp.exp(I_UNIT * sector_mid_angle(sec))
        sec_neg = ((sec + 3) % 8) + 1
        lhs = psi_sector(-z, sec_neg, alpha, beta)
        rhs = SIGMA1 * psi_sector(z, sec, alpha, -beta) * SIGMA3
        max_sym = max(max_sym, frob(lhs - rhs))
    print(f"  [6] Symmetry Psi(-z;a,b) - s1 Psi(z;a,-b) s3:  {mp.nstr(max_sym, 5)}")
    assert max_sym < tol

    # 7. Kummer 1F1 representation of column 1 in sectors 2, 3, 6, 7
    max_kummer = mp.mpf("0")
    for sec in (2, 3, 6, 7):
        z = mp.mpf("0.8") * mp.exp(I_UNIT * sector_mid_angle(sec))
        h = mp.exp(alpha * mp.log(z)) if mp.re(z) > 0 else mp.exp(alpha * mp.log(-z))
        em = mp.exp(-I_UNIT * z / 2)
        c1_exp_0 = h * em * (mp.gamma(1 + alpha - beta) / mp.gamma(1 + 2 * alpha)) * mp.hyp1f1(
            alpha + beta, 1 + 2 * alpha, I_UNIT * z
        )
        c1_exp_1 = h * em * (mp.gamma(1 + alpha + beta) / mp.gamma(1 + 2 * alpha)) * mp.hyp1f1(
            1 + alpha + beta, 1 + 2 * alpha, I_UNIT * z
        )
        psi = psi_sector(z, sec, alpha, beta)
        err = mp.sqrt(abs(psi[0, 0] - c1_exp_0) ** 2 + abs(psi[1, 0] - c1_exp_1) ** 2)
        max_kummer = max(max_kummer, err)
    print(f"  [7] Kummer 1F1 col-1 error (sec 2,3,6,7):      {mp.nstr(max_kummer, 5)}")
    assert max_kummer < tol

    # 8. Pure-root (beta = 0) modified Bessel K_{alpha +/- 1/2} identity
    if beta == 0:
        z = mp.mpc("1.1", "0.4")
        wp = I_UNIT * z / 2
        wm = -I_UNIT * z / 2
        pref = mp.sqrt(z) / (2 * mp.sqrt(mp.pi))
        ep4 = mp.exp(I_UNIT * mp.pi / 4)
        em4 = mp.exp(-I_UNIT * mp.pi / 4)
        Kp_p = mp.besselk(alpha + mp.mpf("0.5"), wp)
        Km_p = mp.besselk(alpha - mp.mpf("0.5"), wp)
        Kp_m = mp.besselk(alpha + mp.mpf("0.5"), wm)
        Km_m = mp.besselk(alpha - mp.mpf("0.5"), wm)
        HR_bessel = pref * mp.matrix([
            [ep4 * (Kp_p + Km_p), em4 * (Km_m - Kp_m)],
            [ep4 * (Km_p - Kp_p), em4 * (Kp_m + Km_m)],
        ])
        err_bessel = frob(H_R(z, alpha, beta) - HR_bessel)
        print(f"  [8] Pure-root Bessel-K identity error:         {mp.nstr(err_bessel, 5)}")
        assert err_bessel < tol

    # 9. Small-z scaling check in sector Omega_2
    r_small = mp.mpf("1e-5")
    z_sm = r_small * mp.exp(I_UNIT * mp.mpf("3") * mp.pi / 8)
    psi_sm = psi_sector(z_sm, 2, alpha, beta)
    col1_n = mp.sqrt(abs(psi_sm[0, 0]) ** 2 + abs(psi_sm[1, 0]) ** 2)
    col2_n = mp.sqrt(abs(psi_sm[0, 1]) ** 2 + abs(psi_sm[1, 1]) ** 2)
    if mp.re(alpha) > 0:
        c1_lim = mp.sqrt(
            abs(mp.gamma(1 + alpha - beta) / mp.gamma(1 + 2 * alpha)) ** 2
            + abs(mp.gamma(1 + alpha + beta) / mp.gamma(1 + 2 * alpha)) ** 2
        )
        c2_lim = mp.sqrt(
            abs(mp.gamma(2 * alpha) * mp.rgamma(alpha + beta)) ** 2
            + abs(mp.gamma(2 * alpha) * mp.rgamma(alpha - beta)) ** 2
        )
        assert abs(col1_n / (r_small ** mp.re(alpha)) - c1_lim) < mp.mpf("1e-3")
        assert abs(col2_n * (r_small ** mp.re(alpha)) - c2_lim) < mp.mpf("1e-2")
        print(f"  [9] Small-z (Re a > 0): |c1|/r^a={mp.nstr(col1_n / r_small**mp.re(alpha), 6)} "
              f"(lim {mp.nstr(c1_lim, 6)}), |c2|*r^a={mp.nstr(col2_n * r_small**mp.re(alpha), 6)} "
              f"(lim {mp.nstr(c2_lim, 6)})")
    elif alpha == 0 and beta != 0:
        col1_0 = mp.matrix([[mp.gamma(1 - beta)], [mp.gamma(1 + beta)]])
        log_coeff = (mp.sin(mp.pi * beta) / mp.pi) * mp.log(-I_UNIT * z_sm)
        c2_diff = mp.sqrt(
            abs(psi_sm[0, 1] - log_coeff * col1_0[0, 0]) ** 2
            + abs(psi_sm[1, 1] - log_coeff * col1_0[1, 0]) ** 2
        )
        assert c2_diff < mp.mpf("50")  # O(1) remainder relative to O(|log r|) leading term
        print(f"  [9] Small-z (a = 0 log): |c2|={mp.nstr(col2_n, 6)}, |c2 - log_lead|={mp.nstr(c2_diff, 6)}")
    elif mp.re(alpha) < 0:
        assert col1_n / (r_small ** mp.re(alpha)) < mp.mpf("20")
        assert col2_n / (r_small ** mp.re(alpha)) < mp.mpf("20")
        print(f"  [9] Small-z (Re a < 0): |c1|/r^a={mp.nstr(col1_n / r_small**mp.re(alpha), 6)}, "
              f"|c2|/r^a={mp.nstr(col2_n / r_small**mp.re(alpha), 6)}")

    # 10. Equivalent 6-ray reduction Psi_hat (Remark 4.3(i): analytic across +/- i R+)
    def psi_hat(z, sec):
        sgn = -1 if sec in (1, 2, 5, 6) else 1
        return psi_sector(z, sec, alpha, beta) * diag2(mp.exp(sgn * I_UNIT * mp.pi * alpha / 2))

    max_6ray = mp.mpf("0")
    for k in (2, 6):
        (z_m, s_m), (z_p, s_p) = side_points(k, mp.mpf("1.4"))
        max_6ray = max(max_6ray, frob(psi_hat(z_p, s_p) - psi_hat(z_m, s_m)))
    (z_m, s_m), (z_p, s_p) = side_points(1, mp.mpf("1.4"))
    max_6ray = max(max_6ray, frob(psi_hat(z_p, s_p) - psi_hat(z_m, s_m) * low(mp.exp(-I_UNIT * mp.pi * (alpha - beta)))))
    (z_m, s_m), (z_p, s_p) = side_points(3, mp.mpf("1.4"))
    max_6ray = max(max_6ray, frob(psi_hat(z_p, s_p) - psi_hat(z_m, s_m) * low(-mp.exp(I_UNIT * mp.pi * (alpha - beta)))))
    (z_m, s_m), (z_p, s_p) = side_points(5, mp.mpf("1.4"))
    max_6ray = max(max_6ray, frob(psi_hat(z_p, s_p) - psi_hat(z_m, s_m) * low(-mp.exp(-I_UNIT * mp.pi * (alpha + beta)))))
    (z_m, s_m), (z_p, s_p) = side_points(7, mp.mpf("1.4"))
    max_6ray = max(max_6ray, frob(psi_hat(z_p, s_p) - psi_hat(z_m, s_m) * low(mp.exp(I_UNIT * mp.pi * (alpha + beta)))))
    print(f"  [10] 6-ray Psi_hat reduction max error:        {mp.nstr(max_6ray, 5)}")
    assert max_6ray < tol


def main():
    test_cases = [
        ("generic Re(alpha) > 0", mp.mpf("0.31"), mp.mpc("0.23", "-0.17")),
        ("negative Re(alpha) in (-1/2, 0)", mp.mpf("-0.22"), mp.mpc("0.15", "0.08")),
        ("pure jump alpha = 0", mp.mpf("0"), mp.mpc("0.29", "-0.11")),
        ("pure root beta = 0", mp.mpf("0.4"), mp.mpf("0")),
        ("trivial alpha = beta = 0", mp.mpf("0"), mp.mpf("0")),
    ]
    for name, alpha, beta in test_cases:
        check_case(name, alpha, beta)
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

