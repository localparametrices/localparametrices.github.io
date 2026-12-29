#!/usr/bin/env python3
"""High-precision verification for Chapter 21: Gauss Hypergeometric (2F1) Parametrix.

Verifies Model RHP 21.1 and Theorem 21.5 across multiple generic real and complex
non-resonant parameter triples (theta_0, theta_1, theta_inf):
  1. Exact Fuchsian residue constraints: Tr(A_k) = 0, det(A_k) = -theta_k^2,
     A_0 + A_1 = -theta_inf * sigma_3, and A_1 = -Psi_1 + theta_inf * [sigma_3, Psi_1].
  2. Exact unit determinant |det Psi(zeta) - 1| < 1e-40 across all quadrants.
  3. Exact traceless Fuchsian ODE Psi'(zeta) = (A_0/zeta + A_1/(zeta - 1)) Psi(zeta)
     verified via high-precision complex differentiation (error < 1e-40).
  4. Exact constant jump on Gamma_0 = (0, 1) (oriented 0 -> 1): Psi_+ = Psi_- M_1,
     and on Gamma_1 = (-inf, 0) (oriented outward 0 -> -inf): Psi_+ = Psi_- M_inf,
     plus analyticity (zero jump) across (1, +inf).
  5. Exact cyclic monodromy relation M_inf * M_1 * M_0 = I, unit determinants,
     and exact traces Tr(M_k) = 2 cos(2 pi theta_k).
  6. Exact large-zeta asymptotic expansion Psi(zeta) = (I + Psi_1/zeta + O(zeta^-2)) zeta^{-theta_inf sigma_3}
     with R^2 * ||Psi * zeta^{theta_inf sigma_3} - (I + Psi_1/zeta)|| stabilizing across radii.
  7. Exact local Frobenius factorizations near zeta = 1 (G_1(zeta) (zeta - 1)^{theta_1 sigma_3} C^(1))
     and near zeta = 0 (G_0(zeta) zeta^{theta_0 sigma_3} C^(0)_+/-), plus M_k = C^(k)^{-1} e^{2pi i theta_k sigma_3} C^(k).
  8. Exact parameter symmetries (theta_0 -> -theta_0, theta_inf -> -theta_inf, theta_1 -> -theta_1),
     diagonal gauge covariance s^{sigma_3} Psi s^{-sigma_3}, and equivalent cut-ray move to (1, +inf).
  9. Exact confluent limit to Chapter 4 (Confluent Hypergeometric ODE) as theta_inf -> inf
     with theta_0 = alpha, theta_1 = theta_inf - beta, zeta = xi / (2 i theta_inf).

Requires: mpmath
"""

import sys
import mpmath as mp

mp.mp.dps = 60

I_UNIT = mp.mpc(0, 1)
EYE2 = mp.matrix([[1, 0], [0, 1]])
SIGMA1 = mp.matrix([[0, 1], [1, 0]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])


def diag2(d):
    return mp.matrix([[d, 0], [0, 1 / d]])


def det2(m):
    return m[0, 0] * m[1, 1] - m[0, 1] * m[1, 0]


def inv2(m):
    d = det2(m)
    return mp.matrix([[m[1, 1] / d, -m[0, 1] / d], [-m[1, 0] / d, m[0, 0] / d]])


def frob(m):
    return mp.sqrt(sum(abs(m[i, j]) ** 2 for i in range(2) for j in range(2)))


def p12_exact(t0, t1, tinf):
    """Canonical off-diagonal (1,2) entry of Psi_1 in trigonometric-monodromy gauge."""
    return (
        mp.gamma(2 * tinf)
        / mp.gamma(2 - 2 * tinf)
        * mp.gamma(1 - tinf - t1 - t0)
        * mp.gamma(1 - tinf - t1 + t0)
        / (mp.gamma(tinf - t1 - t0) * mp.gamma(tinf - t1 + t0))
    )


def p21_exact(t0, t1, tinf):
    """Canonical off-diagonal (2,1) entry of Psi_1: p21(t0, t1, tinf) = p12(t0, t1, -tinf)."""
    return p12_exact(t0, t1, -tinf)


def psi1_exact(t0, t1, tinf):
    a1 = (t0 ** 2 - t1 ** 2 - tinf ** 2) / (2 * tinf)
    return mp.matrix([[-a1, p12_exact(t0, t1, tinf)], [p21_exact(t0, t1, tinf), a1]])


def a1_exact(t0, t1, tinf):
    a1 = (t0 ** 2 - t1 ** 2 - tinf ** 2) / (2 * tinf)
    b1 = (2 * tinf - 1) * p12_exact(t0, t1, tinf)
    c1 = -(2 * tinf + 1) * p21_exact(t0, t1, tinf)
    return mp.matrix([[a1, b1], [c1, -a1]])


def a0_exact(t0, t1, tinf):
    return -tinf * SIGMA3 - a1_exact(t0, t1, tinf)


def psi_gh(z, t0, t1, tinf):
    """Exact 2x2 Gauss hypergeometric parametrix Psi(z; t0, t1, tinf) on C \\ (-inf, 1]."""
    w = 1 / z
    pref = mp.exp(t1 * mp.log(1 - w))
    z_m = mp.exp(-tinf * mp.log(z))
    z_p = mp.exp(tinf * mp.log(z))
    p12 = p12_exact(t0, t1, tinf)
    p21 = p21_exact(t0, t1, tinf)

    f11 = mp.hyp2f1(tinf + t1 + t0, tinf + t1 - t0, 2 * tinf, w)
    f12 = p12 * w * mp.hyp2f1(1 - tinf + t1 + t0, 1 - tinf + t1 - t0, 2 - 2 * tinf, w)
    f21 = p21 * w * mp.hyp2f1(1 + tinf + t1 + t0, 1 + tinf + t1 - t0, 2 + 2 * tinf, w)
    f22 = mp.hyp2f1(-tinf + t1 + t0, -tinf + t1 - t0, -2 * tinf, w)
    return pref * mp.matrix([[f11 * z_m, f12 * z_p], [f21 * z_m, f22 * z_p]])


def M_inf_exact(tinf):
    return diag2(mp.exp(2 * I_UNIT * mp.pi * tinf))


def M_1_exact(t0, t1, tinf):
    denom = I_UNIT * mp.sin(2 * mp.pi * tinf)
    c0 = mp.cos(2 * mp.pi * t0)
    c1 = mp.cos(2 * mp.pi * t1)
    ep = mp.exp(2 * I_UNIT * mp.pi * tinf)
    em = mp.exp(-2 * I_UNIT * mp.pi * tinf)
    return mp.matrix([
        [(c0 - em * c1) / denom, (c0 - mp.cos(2 * mp.pi * (tinf - t1))) / denom],
        [(mp.cos(2 * mp.pi * (tinf + t1)) - c0) / denom, (ep * c1 - c0) / denom],
    ])


def M_0_exact(t0, t1, tinf):
    denom = I_UNIT * mp.sin(2 * mp.pi * tinf)
    c0 = mp.cos(2 * mp.pi * t0)
    c1 = mp.cos(2 * mp.pi * t1)
    ep = mp.exp(2 * I_UNIT * mp.pi * tinf)
    em = mp.exp(-2 * I_UNIT * mp.pi * tinf)
    return mp.matrix([
        [(c1 - em * c0) / denom, -ep * (c0 - mp.cos(2 * mp.pi * (tinf - t1))) / denom],
        [-em * (mp.cos(2 * mp.pi * (tinf + t1)) - c0) / denom, (ep * c0 - c1) / denom],
    ])


def C1_exact(t0, t1, tinf):
    p12 = p12_exact(t0, t1, tinf)
    return mp.matrix([
        [
            mp.gamma(2 * tinf) * mp.gamma(-2 * t1)
            / (mp.gamma(tinf - t1 - t0) * mp.gamma(tinf - t1 + t0)),
            p12 * mp.gamma(2 - 2 * tinf) * mp.gamma(-2 * t1)
            / (mp.gamma(1 - tinf - t1 - t0) * mp.gamma(1 - tinf - t1 + t0)),
        ],
        [
            mp.gamma(2 * tinf) * mp.gamma(2 * t1)
            / (mp.gamma(tinf + t1 + t0) * mp.gamma(tinf + t1 - t0)),
            p12 * mp.gamma(2 - 2 * tinf) * mp.gamma(2 * t1)
            / (mp.gamma(1 - tinf + t1 + t0) * mp.gamma(1 - tinf + t1 - t0)),
        ],
    ])


def C0_plus_exact(t0, t1, tinf):
    p12 = p12_exact(t0, t1, tinf)
    return mp.matrix([
        [
            mp.exp(-I_UNIT * mp.pi * (tinf + t0))
            * mp.gamma(2 * tinf) * mp.gamma(-2 * t0)
            / (mp.gamma(tinf + t1 - t0) * mp.gamma(tinf - t1 - t0)),
            -p12 * mp.exp(I_UNIT * mp.pi * (tinf - t0))
            * mp.gamma(2 - 2 * tinf) * mp.gamma(-2 * t0)
            / (mp.gamma(1 - tinf + t1 - t0) * mp.gamma(1 - tinf - t1 - t0)),
        ],
        [
            mp.exp(-I_UNIT * mp.pi * (tinf - t0))
            * mp.gamma(2 * tinf) * mp.gamma(2 * t0)
            / (mp.gamma(tinf + t1 + t0) * mp.gamma(tinf - t1 + t0)),
            -p12 * mp.exp(I_UNIT * mp.pi * (tinf + t0))
            * mp.gamma(2 - 2 * tinf) * mp.gamma(2 * t0)
            / (mp.gamma(1 - tinf + t1 + t0) * mp.gamma(1 - tinf - t1 + t0)),
        ],
    ])


def check_case(name, t0, t1, tinf):
    print(f"\n=== Case: {name} (t0={t0}, t1={t1}, tinf={tinf}) ===")
    tol_exact = mp.mpf("1e-40")
    tol_jump = mp.mpf("1e-24")

    # 1. Residue matrices A_0, A_1 and relation to Psi_1
    A0 = a0_exact(t0, t1, tinf)
    A1 = a1_exact(t0, t1, tinf)
    Psi1 = psi1_exact(t0, t1, tinf)

    err_tr = max(abs(A0[0, 0] + A0[1, 1]), abs(A1[0, 0] + A1[1, 1]), abs(Psi1[0, 0] + Psi1[1, 1]))
    err_detA = max(abs(det2(A0) + t0 ** 2), abs(det2(A1) + t1 ** 2))
    err_sumA = frob(A0 + A1 + tinf * SIGMA3)
    err_A1_Psi1 = frob(A1 - (-Psi1 + tinf * (SIGMA3 * Psi1 - Psi1 * SIGMA3)))
    print(f"  [1] Residue identities max err:               {mp.nstr(max(err_tr, err_detA, err_sumA, err_A1_Psi1), 5)}")
    assert max(err_tr, err_detA, err_sumA, err_A1_Psi1) < tol_exact

    # 2 & 3. Unit determinant and traceless Fuchsian ODE across 6 points in C \ (-inf, 1]
    test_pts = [
        mp.mpc("2.4", "0.8"),
        mp.mpc("0.35", "0.45"),
        mp.mpc("-1.3", "0.9"),
        mp.mpc("-0.8", "-0.6"),
        mp.mpc("0.65", "-0.35"),
        mp.mpc("1.8", "-1.1"),
    ]
    max_det_err = mp.mpf("0")
    max_ode_err = mp.mpf("0")
    for z in test_pts:
        P = psi_gh(z, t0, t1, tinf)
        max_det_err = max(max_det_err, abs(det2(P) - 1))
        dP = mp.matrix([
            [mp.diff(lambda s, ii=i, jj=j: psi_gh(s, t0, t1, tinf)[ii, jj], z) for j in range(2)]
            for i in range(2)
        ])
        A = A0 / z + A1 / (z - 1)
        max_ode_err = max(max_ode_err, frob(dP - A * P))
    print(f"  [2] Max |det(Psi) - 1| (6 points):            {mp.nstr(max_det_err, 5)}")
    print(f"  [3] Max Fuchsian ODE residual (6 points):     {mp.nstr(max_ode_err, 5)}")
    assert max_det_err < tol_exact and max_ode_err < tol_exact

    # 4. Exact constant jumps on Gamma_0 = (0, 1) (0 -> 1) and Gamma_1 = (-inf, 0) (outward 0 -> -inf)
    #    plus analyticity across (1, +inf).
    M0 = M_0_exact(t0, t1, tinf)
    M1 = M_1_exact(t0, t1, tinf)
    Minf = M_inf_exact(tinf)
    eps = mp.mpf("1e-30")

    max_j0 = mp.mpf("0")
    for x in (mp.mpf("0.18"), mp.mpf("0.5"), mp.mpf("0.83")):
        Pp = psi_gh(x + I_UNIT * eps, t0, t1, tinf)  # + side is Im z > 0
        Pm = psi_gh(x - I_UNIT * eps, t0, t1, tinf)  # - side is Im z < 0
        max_j0 = max(max_j0, frob(Pp - Pm * M1))

    max_j1 = mp.mpf("0")
    for x in (mp.mpf("-0.35"), mp.mpf("-1.6"), mp.mpf("-4.8")):
        Pp = psi_gh(x - I_UNIT * eps, t0, t1, tinf)  # outward 0 -> -inf: + side is Im z < 0
        Pm = psi_gh(x + I_UNIT * eps, t0, t1, tinf)  # - side is Im z > 0
        max_j1 = max(max_j1, frob(Pp - Pm * Minf))

    max_nojump = mp.mpf("0")
    for x in (mp.mpf("1.35"), mp.mpf("2.9")):
        Pp = psi_gh(x + I_UNIT * eps, t0, t1, tinf)
        Pm = psi_gh(x - I_UNIT * eps, t0, t1, tinf)
        max_nojump = max(max_nojump, frob(Pp - Pm))

    print(f"  [4] Jump err Gamma_0 (M1): {mp.nstr(max_j0, 5)}, "
          f"Gamma_1 (Minf): {mp.nstr(max_j1, 5)}, (1,+inf) continuity: {mp.nstr(max_nojump, 5)}")
    assert max_j0 < tol_jump and max_j1 < tol_jump and max_nojump < tol_jump

    # 5. Cyclic monodromy M_inf * M_1 * M_0 = I, unit determinants, traces 2 cos(2 pi theta_k)
    err_cyc = frob(Minf * M1 * M0 - EYE2)
    err_mdet = max(abs(det2(M0) - 1), abs(det2(M1) - 1), abs(det2(Minf) - 1))
    err_mtr = max(
        abs(M0[0, 0] + M0[1, 1] - 2 * mp.cos(2 * mp.pi * t0)),
        abs(M1[0, 0] + M1[1, 1] - 2 * mp.cos(2 * mp.pi * t1)),
        abs(Minf[0, 0] + Minf[1, 1] - 2 * mp.cos(2 * mp.pi * tinf)),
    )
    # Also check product-to-sum form of off-diagonal entries of M1
    s_12 = 2 * mp.sin(mp.pi * (tinf - t1 - t0)) * mp.sin(mp.pi * (tinf - t1 + t0)) / (I_UNIT * mp.sin(2 * mp.pi * tinf))
    s_21 = -2 * mp.sin(mp.pi * (tinf + t1 + t0)) * mp.sin(mp.pi * (tinf + t1 - t0)) / (I_UNIT * mp.sin(2 * mp.pi * tinf))
    err_trig = max(abs(M1[0, 1] - s_12), abs(M1[1, 0] - s_21))
    print(f"  [5] Cyclic M_inf M_1 M_0 = I err: {mp.nstr(err_cyc, 5)}, "
          f"det/tr/trig err: {mp.nstr(max(err_mdet, err_mtr, err_trig), 5)}")
    assert max(err_cyc, err_mdet, err_mtr, err_trig) < tol_exact

    # 6. Uniform large-zeta asymptotics (I + Psi_1/zeta + O(zeta^-2)) zeta^{-theta_inf sigma_3}
    radii = [mp.mpf("25"), mp.mpf("60"), mp.mpf("150")]
    angles = [mp.mpf("0.4"), mp.mpf("1.7"), mp.mpf("-2.4"), mp.mpf("-0.8")]
    r2_errs = []
    for R in radii:
        max_lead = mp.mpf("0")
        max_sub = mp.mpf("0")
        for ang in angles:
            z = R * mp.exp(I_UNIT * ang)
            P = psi_gh(z, t0, t1, tinf)
            Rm = P * diag2(mp.exp(tinf * mp.log(z)))
            max_lead = max(max_lead, frob(Rm - EYE2))
            max_sub = max(max_sub, frob(Rm - (EYE2 + Psi1 / z)))
        r2_errs.append(R ** 2 * max_sub)
        print(f"  [6] R={mp.nstr(R, 4)}: ||R-I||={mp.nstr(max_lead, 4)}, "
              f"||R-(I+Psi1/z)||={mp.nstr(max_sub, 4)}, R^2*err={mp.nstr(R**2 * max_sub, 5)}")
    assert r2_errs[2] < mp.mpf("1.25") * r2_errs[1] and r2_errs[1] < mp.mpf("1.25") * r2_errs[0]

    # 7. Exact local Frobenius factorizations near zeta = 1 and zeta = 0
    C1 = C1_exact(t0, t1, tinf)
    G1_0 = mp.matrix([[1, 1], [(t1 - A1[0, 0]) / A1[0, 1], (-t1 - A1[0, 0]) / A1[0, 1]]])
    err_C1_diag = frob(M1 - inv2(C1) * diag2(mp.exp(2 * I_UNIT * mp.pi * t1)) * C1)
    err_G1_det = abs(det2(G1_0) * det2(C1) - 1)
    z1_a = 1 + mp.mpf("1e-7") * mp.exp(I_UNIT * mp.mpf("0.9"))
    z1_b = 1 + mp.mpf("1e-10") * mp.exp(I_UNIT * mp.mpf("0.9"))
    g1_err_a = frob(psi_gh(z1_a, t0, t1, tinf) * inv2(C1) * diag2(mp.exp(-t1 * mp.log(z1_a - 1))) - G1_0)
    g1_err_b = frob(psi_gh(z1_b, t0, t1, tinf) * inv2(C1) * diag2(mp.exp(-t1 * mp.log(z1_b - 1))) - G1_0)
    assert err_C1_diag < tol_exact and err_G1_det < tol_exact
    assert g1_err_b < mp.mpf("2e-3") * g1_err_a

    C0p = C0_plus_exact(t0, t1, tinf)
    C0m = C0p * inv2(M1)
    G0_0 = mp.matrix([[1, 1], [(t0 - A0[0, 0]) / A0[0, 1], (-t0 - A0[0, 0]) / A0[0, 1]]])
    err_C0_diag = frob(M0 - inv2(C0p) * diag2(mp.exp(2 * I_UNIT * mp.pi * t0)) * C0p)
    err_C0_cut = frob(inv2(C0p) * diag2(mp.exp(-2 * I_UNIT * mp.pi * t0)) * C0m - Minf)
    err_G0_det = abs(det2(G0_0) * det2(C0p) - 1)
    z0_p = mp.mpf("1e-9") * mp.exp(I_UNIT * mp.mpf("1.1"))
    z0_m = mp.mpf("1e-9") * mp.exp(-I_UNIT * mp.mpf("1.1"))
    g0_err_p = frob(psi_gh(z0_p, t0, t1, tinf) * inv2(C0p) * diag2(mp.exp(-t0 * mp.log(z0_p))) - G0_0)
    g0_err_m = frob(psi_gh(z0_m, t0, t1, tinf) * inv2(C0m) * diag2(mp.exp(-t0 * mp.log(z0_m))) - G0_0)
    print(f"  [7] Local Frobenius: diag err={mp.nstr(max(err_C1_diag, err_C0_diag, err_C0_cut), 5)}, "
          f"|G1-G1(1)|@1e-10={mp.nstr(g1_err_b, 4)}, |G0-G0(0)|@1e-9={mp.nstr(max(g0_err_p, g0_err_m), 4)}")
    assert max(err_C0_diag, err_C0_cut, err_G0_det) < tol_exact
    assert g0_err_p < mp.mpf("1e-6") and g0_err_m < mp.mpf("1e-6")

    # 8. Exact symmetries and equivalent cut-ray move to (1, +inf)
    zs = mp.mpc("0.72", "0.61")
    err_sym_t0 = frob(psi_gh(zs, -t0, t1, tinf) - psi_gh(zs, t0, t1, tinf))
    err_sym_tinf = frob(psi_gh(zs, t0, t1, -tinf) - SIGMA1 * psi_gh(zs, t0, t1, tinf) * SIGMA1)
    kap = mp.sqrt(
        mp.sin(mp.pi * (tinf + t1 + t0))
        * mp.sin(mp.pi * (tinf + t1 - t0))
        / (mp.sin(mp.pi * (tinf - t1 + t0)) * mp.sin(mp.pi * (tinf - t1 - t0)))
    )
    K = diag2(kap)
    err_sym_t1 = frob(psi_gh(zs, t0, -t1, tinf) - K * psi_gh(zs, t0, t1, tinf) * inv2(K))

    # Cut move to [0, 1] U (1, +inf): Psi_tilde = Psi (Im > 0), Psi * Minf^{-1} (Im < 0)
    def psi_tilde(z):
        return psi_gh(z, t0, t1, tinf) if mp.im(z) > 0 else psi_gh(z, t0, t1, tinf) * inv2(Minf)

    err_cm_neg = frob(psi_tilde(mp.mpf("-1.2") + I_UNIT * eps) - psi_tilde(mp.mpf("-1.2") - I_UNIT * eps))
    err_cm_01 = frob(psi_tilde(mp.mpf("0.5") + I_UNIT * eps) - psi_tilde(mp.mpf("0.5") - I_UNIT * eps) * inv2(M0))
    err_cm_pos = frob(psi_tilde(mp.mpf("1.9") + I_UNIT * eps) - psi_tilde(mp.mpf("1.9") - I_UNIT * eps) * Minf)
    print(f"  [8] Symmetries max err: {mp.nstr(max(err_sym_t0, err_sym_tinf, err_sym_t1), 5)}, "
          f"cut-move to (1,+inf) err: {mp.nstr(max(err_cm_neg, err_cm_01, err_cm_pos), 5)}")
    assert max(err_sym_t0, err_sym_tinf, err_sym_t1) < tol_exact
    assert max(err_cm_neg, err_cm_01, err_cm_pos) < tol_jump


def check_confluent_limit():
    """Verify exact confluent degeneration to Chapter 4 (Confluent Hypergeometric ODE)."""
    print("\n=== Confluent Limit to Chapter 4 (Confluent Hypergeometric) ===")
    alpha = mp.mpf("0.31")
    beta = mp.mpc("0.23", "-0.17")
    A0_CH = mp.matrix([
        [-beta, mp.gamma(1 + alpha - beta) / mp.gamma(alpha + beta)],
        [mp.gamma(1 + alpha + beta) / mp.gamma(alpha - beta), beta],
    ])
    xi = mp.mpc("1.4", "0.65")
    A_CH = -I_UNIT * mp.mpf("0.5") * SIGMA3 + A0_CH / xi

    errs = []
    for L_str in ("50.37", "200.37", "800.37"):
        L = mp.mpf(L_str)
        A0_g = a0_exact(alpha, L - beta, L)
        A1_g = a1_exact(alpha, L - beta, L)
        dL = mp.sqrt(A0_CH[0, 1] / A0_g[0, 1])
        DL = diag2(dL)
        A_rescaled = DL * (A0_g / xi + A1_g / (xi - 2 * I_UNIT * L)) * inv2(DL)
        err = frob(A_rescaled - A_CH)
        errs.append(err)
        print(f"  L={L_str}: ||D A_GH(xi/(2iL)) D^-1 / (2iL) - A_CH(xi)|| = {mp.nstr(err, 5)}, L*err = {mp.nstr(L * err, 5)}")
    assert errs[2] < mp.mpf("1e-3") and errs[2] < mp.mpf("0.3") * errs[1] < mp.mpf("0.09") * errs[0]


def main():
    test_cases = [
        ("generic complex", mp.mpc("0.21", "0.13"), mp.mpc("0.34", "-0.09"), mp.mpc("0.17", "0.22")),
        ("real L2 strip |Re theta_k| < 1/2", mp.mpf("0.19"), mp.mpf("0.31"), mp.mpf("0.41")),
        ("large real exponents |Re theta_k| > 1/2", mp.mpf("0.73"), mp.mpf("1.17"), mp.mpf("0.89")),
        ("purely imaginary (unitary-type)", mp.mpc("0", "0.29"), mp.mpc("0", "-0.43"), mp.mpc("0", "0.37")),
    ]
    for name, t0, t1, tinf in test_cases:
        check_case(name, t0, t1, tinf)
    check_confluent_limit()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
