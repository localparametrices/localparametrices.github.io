"""Verification script for Chapter 16 (folder 03-parabolic-cylinder): Parabolic Cylinder Parametrix.

Checks against the exact formulas in chapters/03-parabolic-cylinder/index.html:
1. Constant-jump Miller model Q(lambda; p, tau) with tau^2 = exp(2*pi*p) - 1 on
   the 5 outward rays Sigma_1..Sigma_5: cyclic consistency J_1 J_2 J_3 J_4 J_5 = I,
   exact sector-boundary jumps and finite-offset jumps for generic complex (p, tau).
2. Explicit Weber parabolic cylinder solution Q^(j) (Theorem 16.2):
   coefficients r(p, tau), s(p, tau) with r*s = -2p, unit determinant |det Q - 1| < 1e-30,
   traceless ODE dQ/dlambda = [[-i*lambda, r], [s, i*lambda]] Q, parity symmetry
   sigma_3 Q(-lambda) sigma_3 = Q(lambda) exp(-/+ pi*p*sigma_3), and p -> 0 limit.
3. Uniform large-lambda asymptotic expansion (16.2.3) in all 5 sectors, verifying
   the lambda^{-1} and lambda^{-2} terms and O(lambda^{-4}) diagonal / O(lambda^{-3})
   off-diagonal remainders.
4. Diagonal conjugation Q(lambda; p, tau_+, tau_-) = kappa^{sigma_3} Q(lambda; p, tau) kappa^{-sigma_3}
   (16.3.1), plus focusing (s = -conj(r), sigma_2 Schwarz symmetry) and defocusing
   (s = +conj(r), sigma_1 Schwarz symmetry) specializations.
5. Exact literature equivalences to [Miller2018] App. A, [DiengMcLaughlinMiller2019] §3.4,
   [BorgheseJenkinsMcLaughlin2018] App. A (4-ray collapse), and [DeiftZhou1993] §4 (folded onto R).
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I = mp.j
PI = mp.pi
TWO_PI = 2 * PI
SIGMA1 = mp.matrix([[0, 1], [1, 0]])
SIGMA2 = mp.matrix([[0, -I], [I, 0]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])
EYE2 = mp.eye(2)


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def mat_conj(M: mp.matrix) -> mp.matrix:
    return mp.matrix([[mp.conj(M[r, c]) for c in range(M.cols)] for r in range(M.rows)])


def diag_exp_s3(w: mp.mpc) -> mp.matrix:
    return mp.matrix([[mp.exp(w), 0], [0, mp.exp(-w)]])


def wrap_angle(theta: mp.mpf) -> mp.mpf:
    while theta <= -PI:
        theta += TWO_PI
    while theta > PI:
        theta -= TWO_PI
    return theta


def weber_U(b: mp.mpc, z: mp.mpc) -> mp.mpc:
    """Weber parabolic cylinder function U(b, z) = D_{-1/2 - b}(z) [DLMF (12.2.5)]."""
    return mp.pcfd(-mp.mpf("0.5") - b, z)


def miller_rs(p: mp.mpc, tau: mp.mpc) -> tuple[mp.mpc, mp.mpc]:
    """Coefficients r(p, tau), s(p, tau) from eq. (16.2.1)."""
    r_val = (
        2
        * mp.exp(I * PI / 4)
        * mp.sqrt(PI)
        * mp.exp(PI * p / 2)
        * mp.exp(I * p * mp.log(2))
        / (tau * mp.gamma(I * p))
    )
    s_val = (
        mp.exp(3 * I * PI / 4)
        / mp.sqrt(PI)
        * tau
        * p
        * mp.gamma(I * p)
        * mp.exp(-PI * p / 2)
        * mp.exp(-I * p * mp.log(2))
    )
    assert abs(r_val * s_val + 2 * p) < mp.mpf("1e-35"), abs(r_val * s_val + 2 * p)
    return r_val, s_val


def miller_jumps(p: mp.mpc, tau: mp.mpc) -> list[mp.matrix]:
    """Outward constant jump matrices J_1..J_5 from eq. (16.1.1)."""
    em2 = mp.exp(-TWO_PI * p)
    J1 = mp.matrix([[1, 0], [tau, 1]])
    J2 = mp.matrix([[1, -tau * em2], [0, 1]])
    J3 = diag_exp_s3(-TWO_PI * p)
    J4 = mp.matrix([[1, 0], [-tau * em2, 1]])
    J5 = mp.matrix([[1, tau], [0, 1]])
    return [J1, J2, J3, J4, J5]


def miller_cols(lam: mp.mpc, p: mp.mpc, tau: mp.mpc):
    """Four entire column vectors u_1, u_2, v_1, v_2 from eq. (16.2.2)."""
    r_val, s_val = miller_rs(p, tau)
    a = mp.mpf("0.5") - I * p
    t = mp.sqrt(2) * mp.exp(-I * PI / 4) * lam
    ep = mp.exp(PI * p)

    def u1_fn(z: mp.mpc) -> mp.matrix:
        tz = mp.sqrt(2) * mp.exp(-I * PI / 4) * z
        pref = mp.exp(I * p * mp.log(2) / 2) * mp.exp(-PI * p / 4)
        return pref * mp.matrix([
            [weber_U(-a, I * tz)],
            [mp.exp(3 * I * PI / 4) / mp.sqrt(2) * s_val * weber_U(1 - a, I * tz)],
        ])

    def v1_fn(z: mp.mpc) -> mp.matrix:
        tz = mp.sqrt(2) * mp.exp(-I * PI / 4) * z
        pref = mp.exp(-I * p * mp.log(2) / 2) * mp.exp(-PI * p / 4)
        return pref * mp.matrix([
            [mp.exp(-3 * I * PI / 4) / mp.sqrt(2) * r_val * weber_U(a, tz)],
            [weber_U(a - 1, tz)],
        ])

    u1 = u1_fn(lam)
    u2 = ep * SIGMA3 * u1_fn(-lam)
    v1 = v1_fn(lam)
    v2 = -ep * SIGMA3 * v1_fn(-lam)
    return u1, u2, v1, v2


def hcat(c1: mp.matrix, c2: mp.matrix) -> mp.matrix:
    return mp.matrix([[c1[0, 0], c2[0, 0]], [c1[1, 0], c2[1, 0]]])


def Q_sector(sec: int, lam: mp.mpc, p: mp.mpc, tau: mp.mpc) -> mp.matrix:
    """Explicit solution Q^(j)(lambda; p, tau) on sector S_j (j in {0, 1, 2, -2, -1})."""
    u1, u2, v1, v2 = miller_cols(lam, p, tau)
    em2 = mp.exp(-TWO_PI * p)
    if sec == 0:
        return hcat(u1, v1)
    if sec == 1:
        return hcat(u2, v1)
    if sec == 2:
        return hcat(u2, em2 * v2)
    if sec == -2:
        return hcat(em2 * u2, v2)
    if sec == -1:
        return hcat(u1, v2)
    raise ValueError(f"Unknown sector {sec}")


def sector_of(lam: mp.mpc) -> int:
    ang = wrap_angle(mp.arg(lam))
    if -PI / 4 < ang < PI / 4:
        return 0
    if PI / 4 < ang < 3 * PI / 4:
        return 1
    if 3 * PI / 4 < ang < PI:
        return 2
    if -PI < ang < -3 * PI / 4:
        return -2
    if -3 * PI / 4 < ang < -PI / 4:
        return -1
    raise ValueError(f"Point lies on ray: arg={ang}")


def check_symbolic_identities() -> None:
    p, tau, tp, tm, kap = sp.symbols("p tau tp tm kap")
    e2p = sp.exp(2 * sp.pi * p)
    em2p = sp.exp(-2 * sp.pi * p)

    # Symmetric model cyclic product J_1 J_2 J_3 J_4 J_5 = I under tau^2 = e^{2 pi p} - 1
    J1 = sp.Matrix([[1, 0], [tau, 1]])
    J2 = sp.Matrix([[1, -tau * em2p], [0, 1]])
    J3 = sp.diag(em2p, e2p)
    J4 = sp.Matrix([[1, 0], [-tau * em2p, 1]])
    J5 = sp.Matrix([[1, tau], [0, 1]])
    prod = (J1 * J2 * J3 * J4 * J5).applyfunc(
        lambda e: sp.simplify(sp.rem(sp.expand(e), tau**2 - (e2p - 1), tau))
    )
    assert prod == sp.eye(2), prod

    # Conjugated (tau_+, tau_-) model cyclic product under tau_+ * tau_- = e^{2 pi p} - 1
    D = sp.diag(kap, 1 / kap)
    Dinv = sp.diag(1 / kap, kap)
    for Jk, target in [
        (J1, sp.Matrix([[1, 0], [tp, 1]])),
        (J2, sp.Matrix([[1, -tm * em2p], [0, 1]])),
        (J3, J3),
        (J4, sp.Matrix([[1, 0], [-tp * em2p, 1]])),
        (J5, sp.Matrix([[1, tm], [0, 1]])),
    ]:
        diff = (D * Jk * Dinv - target).applyfunc(
            lambda e: sp.simplify(e.subs(kap**2, tm / tau).subs(tau**2, tp * tm))
        )
        assert diff == sp.zeros(2), (target, diff)
    print("[symbolic] cyclic J1..J5 = I and diagonal conjugation (16.3.1) = OK")


def check_generic_complex_case(p: mp.mpc, sign_tau: int, label: str) -> None:
    tau = sign_tau * mp.sqrt(mp.exp(TWO_PI * p) - 1)
    r_val, s_val = miller_rs(p, tau)
    Js = miller_jumps(p, tau)
    J1, J2, J3, J4, J5 = Js

    # 1. Cyclic product
    cyc_err = mat_inf_norm(J1 * J2 * J3 * J4 * J5 - EYE2)
    assert cyc_err < mp.mpf("1e-35"), (label, cyc_err)

    # 2. Exact jumps on all 5 outward rays (Sigma_k: + is CCW side, - is CW side)
    rays = [
        (1, PI / 4, 1, 0, J1),
        (2, 3 * PI / 4, 2, 1, J2),
        (3, PI, -2, 2, J3),
        (4, -3 * PI / 4, -1, -2, J4),
        (5, -PI / 4, 0, -1, J5),
    ]
    radii = [mp.mpf("0.6"), mp.mpf("1.5"), mp.mpf("2.8")]
    max_jump = mp.mpf(0)
    for k, theta, sp_s, sm_s, Jk in rays:
        for rad in radii:
            lam = rad * mp.exp(I * theta)
            err = mat_inf_norm(Q_sector(sp_s, lam, p, tau) - Q_sector(sm_s, lam, p, tau) * Jk)
            max_jump = max(max_jump, err)
            assert err < mp.mpf("1e-30"), f"{label} ray {k} r={rad}: {err}"

    # Finite-offset wrapped jump check
    eps = mp.mpf("1e-14")
    max_off = mp.mpf(0)
    for k, theta, _sp, _sm, Jk in rays:
        ang_p = wrap_angle(theta + eps)
        ang_m = wrap_angle(theta - eps)
        for rad in radii:
            lp = rad * mp.exp(I * ang_p)
            lm = rad * mp.exp(I * ang_m)
            Qp = Q_sector(sector_of(lp), lp, p, tau)
            Qm = Q_sector(sector_of(lm), lm, p, tau)
            max_off = max(max_off, mat_inf_norm(Qp - Qm * Jk))
    assert max_off < mp.mpf("1e-10"), (label, max_off)

    # 3. Unit determinant across all 5 sectors
    sec_angles = [(0, mp.mpf(0)), (1, PI / 2), (2, 7 * PI / 8), (-2, -7 * PI / 8), (-1, -PI / 2)]
    max_det = mp.mpf(0)
    for sec, ang in sec_angles:
        for rad in [mp.mpf("0.5"), mp.mpf("1.7"), mp.mpf("3.1")]:
            lam = rad * mp.exp(I * ang)
            max_det = max(max_det, abs(det2(Q_sector(sec, lam, p, tau)) - 1))
    assert max_det < mp.mpf("1e-30"), (label, max_det)

    # 4. Parity symmetry: sigma_3 Q(-lambda) sigma_3 = Q(lambda) exp(-/+ pi*p*sigma_3) on C^+/-
    max_par = mp.mpf(0)
    for ang, sgn in [(mp.mpf("0.2"), 1), (PI / 2, 1), (7 * PI / 8, 1), (-mp.mpf("0.2"), -1), (-PI / 2, -1), (-7 * PI / 8, -1)]:
        lam = mp.mpf("1.4") * mp.exp(I * ang)
        lhs = SIGMA3 * Q_sector(sector_of(-lam), -lam, p, tau) * SIGMA3
        rhs = Q_sector(sector_of(lam), lam, p, tau) * diag_exp_s3(-sgn * PI * p)
        max_par = max(max_par, mat_inf_norm(lhs - rhs))
    assert max_par < mp.mpf("1e-30"), (label, max_par)

    # 5. Traceless ODE dQ/dlambda = [[-i*lambda, r], [s, i*lambda]] Q
    h = mp.mpf("1e-12")
    max_ode = mp.mpf(0)
    for sec, ang in sec_angles:
        lam = mp.mpf("1.4") * mp.exp(I * ang)
        A = mp.matrix([[-I * lam, r_val], [s_val, I * lam]])
        assert A[0, 0] + A[1, 1] == 0
        fd = (Q_sector(sec, lam + h, p, tau) - Q_sector(sec, lam - h, p, tau)) / (2 * h)
        max_ode = max(max_ode, mat_inf_norm(fd - A * Q_sector(sec, lam, p, tau)))
    assert max_ode < mp.mpf("1e-17"), (label, max_ode)

    # 6. Asymptotic expansion (16.2.3) in all 5 sectors (and near Sigma_3)
    Q1 = mp.matrix([[0, r_val / (2 * I)], [-s_val / (2 * I), 0]])
    Q2 = mp.matrix([[p * (-I * p - 1) / 4, 0], [0, p * (I * p - 1) / 4]])
    test_pts = sec_angles + [(2, PI - mp.mpf("1e-3")), (-2, -PI + mp.mpf("1e-3"))]
    max_diag_r30 = mp.mpf(0)
    max_off_r30 = mp.mpf(0)
    for sec, ang in test_pts:
        e1_list, e2_diag, e2_off = [], [], []
        for rad in [mp.mpf(15), mp.mpf(22), mp.mpf(30)]:
            lam = rad * mp.exp(I * ang)
            Q = Q_sector(sec, lam, p, tau)
            lam_ip = mp.exp(I * p * (mp.log(rad) + I * ang))
            ph = mp.exp(I * lam * lam / 2)
            M = Q * mp.matrix([[ph * lam_ip, 0], [0, 1 / (ph * lam_ip)]])
            e1_list.append(mat_inf_norm(M - (EYE2 + Q1 / lam)))
            rem2 = M - (EYE2 + Q1 / lam + Q2 / (lam * lam))
            e2_diag.append(max(abs(rem2[0, 0]), abs(rem2[1, 1])))
            e2_off.append(max(abs(rem2[0, 1]), abs(rem2[1, 0])))
        rat1 = e1_list[1] / e1_list[2]
        rat2_off = e2_off[1] / e2_off[2]
        rat2_diag = e2_diag[1] / e2_diag[2]
        max_off_r30 = max(max_off_r30, e2_off[2] * 30**3)
        max_diag_r30 = max(max_diag_r30, e2_diag[2] * 30**4)
        assert abs(rat1 - (mp.mpf(30) / 22) ** 2) < mp.mpf("0.3"), (label, sec, rat1)
        assert abs(rat2_off - (mp.mpf(30) / 22) ** 3) < mp.mpf("0.5"), (label, sec, rat2_off)
        assert abs(rat2_diag - (mp.mpf(30) / 22) ** 4) < mp.mpf("0.9"), (label, sec, rat2_diag)

    print(
        f"[{label}] cyc={mp.nstr(cyc_err,3)}, jump={mp.nstr(max_jump,3)}, "
        f"off={mp.nstr(max_off,3)}, det={mp.nstr(max_det,3)}, par={mp.nstr(max_par,3)}, "
        f"ode={mp.nstr(max_ode,3)}, off*30^3={mp.nstr(max_off_r30,3)}, diag*30^4={mp.nstr(max_diag_r30,3)}"
    )


def check_conjugation_and_schwarz() -> None:
    # 1. Generic decoupled (tau_+, tau_-) diagonal conjugation (16.3.1)
    p = mp.mpc("0.31", "0.24")
    tau = mp.sqrt(mp.exp(TWO_PI * p) - 1)
    tau_p = mp.mpc("1.4", "-0.6")
    tau_m = (mp.exp(TWO_PI * p) - 1) / tau_p
    kap = mp.sqrt(tau_m / tau)
    K = mp.matrix([[kap, 0], [0, 1 / kap]])
    Kinv = mp.matrix([[1 / kap, 0], [0, kap]])

    def Q_gen(sec: int, lam: mp.mpc) -> mp.matrix:
        return K * Q_sector(sec, lam, p, tau) * Kinv

    em2 = mp.exp(-TWO_PI * p)
    J_gen = [
        (PI / 4, 1, 0, mp.matrix([[1, 0], [tau_p, 1]])),
        (3 * PI / 4, 2, 1, mp.matrix([[1, -tau_m * em2], [0, 1]])),
        (PI, -2, 2, diag_exp_s3(-TWO_PI * p)),
        (-3 * PI / 4, -1, -2, mp.matrix([[1, 0], [-tau_p * em2, 1]])),
        (-PI / 4, 0, -1, mp.matrix([[1, tau_m], [0, 1]])),
    ]
    max_jgen = mp.mpf(0)
    for th, sp_s, sm_s, Jk in J_gen:
        lam = mp.mpf("1.3") * mp.exp(I * th)
        max_jgen = max(max_jgen, mat_inf_norm(Q_gen(sp_s, lam) - Q_gen(sm_s, lam) * Jk))
    assert max_jgen < mp.mpf("1e-32"), max_jgen

    # 2. Focusing case: r_0 in C \ {0}
    r0_f = mp.mpc("0.63", "0.41")
    nu_f = mp.log(1 + abs(r0_f) ** 2) / TWO_PI
    tau_f = abs(r0_f)
    kap_f = mp.sqrt(mp.conj(r0_f) / tau_f)
    Kf = mp.matrix([[kap_f, 0], [0, 1 / kap_f]])
    Kfinv = mp.matrix([[1 / kap_f, 0], [0, kap_f]])
    rf, sf = miller_rs(nu_f, tau_f)
    rf_c, sf_c = (kap_f**2) * rf, (kap_f**-2) * sf
    assert abs(sf_c + mp.conj(rf_c)) < mp.mpf("1e-35"), abs(sf_c + mp.conj(rf_c))

    max_schw_f = mp.mpf(0)
    for ang in [mp.mpf("0.2"), mp.mpf("1.1"), mp.mpf("2.8"), mp.mpf("-2.8"), mp.mpf("-1.1")]:
        lam = mp.mpf("1.6") * mp.exp(I * ang)
        lamc = mp.conj(lam)
        lhs = Kf * Q_sector(sector_of(lam), lam, nu_f, tau_f) * Kfinv
        rhs = SIGMA2 * mat_conj(Kf * Q_sector(sector_of(lamc), lamc, nu_f, tau_f) * Kfinv) * SIGMA2
        max_schw_f = max(max_schw_f, mat_inf_norm(lhs - rhs))
    assert max_schw_f < mp.mpf("1e-30"), max_schw_f

    # 3. Defocusing case: 0 < |r_0| < 1
    r0_d = mp.mpc("0.42", "-0.37")
    p_d = mp.log(1 - abs(r0_d) ** 2) / TWO_PI
    tau_d = I * abs(r0_d)
    kap_d = mp.sqrt(I * mp.conj(r0_d) / abs(r0_d))
    Kd = mp.matrix([[kap_d, 0], [0, 1 / kap_d]])
    Kdinv = mp.matrix([[1 / kap_d, 0], [0, kap_d]])
    rd, sd = miller_rs(p_d, tau_d)
    rd_c, sd_c = (kap_d**2) * rd, (kap_d**-2) * sd
    assert abs(sd_c - mp.conj(rd_c)) < mp.mpf("1e-35"), abs(sd_c - mp.conj(rd_c))

    max_schw_d = mp.mpf(0)
    for ang in [mp.mpf("0.2"), mp.mpf("1.1"), mp.mpf("2.8"), mp.mpf("-2.8"), mp.mpf("-1.1")]:
        lam = mp.mpf("1.6") * mp.exp(I * ang)
        lamc = mp.conj(lam)
        lhs = Kd * Q_sector(sector_of(lam), lam, p_d, tau_d) * Kdinv
        rhs = SIGMA1 * mat_conj(Kd * Q_sector(sector_of(lamc), lamc, p_d, tau_d) * Kdinv) * SIGMA1
        max_schw_d = max(max_schw_d, mat_inf_norm(lhs - rhs))
    assert max_schw_d < mp.mpf("1e-30"), max_schw_d

    # 4. p -> 0 limit: Q(lambda; 0, 0) = exp(-i*lambda^2/2 * sigma_3) (error is O(tau) = O(sqrt(p)))
    lam_lim = mp.mpc("0.8", "0.5")
    p_tiny = mp.mpf("1e-32")
    tau_tiny = mp.sqrt(mp.exp(TWO_PI * p_tiny) - 1)
    err_p0 = mat_inf_norm(Q_sector(0, lam_lim, p_tiny, tau_tiny) - diag_exp_s3(-I * lam_lim**2 / 2))
    assert err_p0 < mp.mpf("1e-14"), err_p0

    print(
        f"[conjugation/Schwarz] gen_jump={mp.nstr(max_jgen,3)}, "
        f"foc_schw={mp.nstr(max_schw_f,3)}, def_schw={mp.nstr(max_schw_d,3)}, p->0={mp.nstr(err_p0,3)}"
    )


def check_literature_equivalences() -> None:
    # 1. [Miller2018] App. A, RHP A.1 & Fig. 9: P = Q * exp(i*lambda^2/2 * sigma_3), Sigma_{2,3,4} inward
    p = mp.mpc("0.27", "-0.19")
    tau = mp.sqrt(mp.exp(TWO_PI * p) - 1)
    em2 = mp.exp(-TWO_PI * p)
    rad = mp.mpf("1.3")
    def P_mil(sec: int, lam: mp.mpc) -> mp.matrix:
        return Q_sector(sec, lam, p, tau) * diag_exp_s3(I * lam * lam / 2)

    # Inward on Sigma_2 (+ is S_1, - is S_2), Sigma_3 (+ is S_2, - is S_-2), Sigma_4 (+ is S_-2, - is S_-1)
    # P_+ = P_- (e^{-i lam^2/2 s3} J_k e^{i lam^2/2 s3}): lower-tri gets e^{+i lam^2}, upper-tri gets e^{-i lam^2}
    mil_rays = [
        (PI / 4, 1, 0, lambda z: mp.matrix([[1, 0], [tau * mp.exp(I * z * z), 1]])),
        (3 * PI / 4, 1, 2, lambda z: mp.matrix([[1, tau * em2 * mp.exp(-I * z * z)], [0, 1]])),
        (PI, 2, -2, lambda z: diag_exp_s3(TWO_PI * p)),
        (-3 * PI / 4, -2, -1, lambda z: mp.matrix([[1, 0], [tau * em2 * mp.exp(I * z * z), 1]])),
        (-PI / 4, 0, -1, lambda z: mp.matrix([[1, tau * mp.exp(-I * z * z)], [0, 1]])),
    ]
    err_mil = mp.mpf(0)
    for th, sp_s, sm_s, Jfn in mil_rays:
        lam = rad * mp.exp(I * th)
        err_mil = max(err_mil, mat_inf_norm(P_mil(sp_s, lam) - P_mil(sm_s, lam) * Jfn(lam)))
    assert err_mil < mp.mpf("1e-30"), err_mil

    # 2. [DiengMcLaughlinMiller2019] §3.4, RHP 3 (defocusing, m in (0, 1))
    m_dmm = mp.mpf("0.57")
    p_dmm = mp.log(1 - m_dmm**2) / TWO_PI
    tau_dmm = I * m_dmm
    K_dmm = diag_exp_s3(I * PI / 4)
    K_dmm_inv = diag_exp_s3(-I * PI / 4)

    def U_dmm(sec: int, z: mp.mpc) -> mp.matrix:
        return K_dmm * Q_sector(sec, z, p_dmm, tau_dmm) * K_dmm_inv

    def P_dmm(sec: int, z: mp.mpc) -> mp.matrix:
        return U_dmm(sec, z) * diag_exp_s3(I * z * z / 2)

    # Constant jumps of U_dmm with inward Sigma_{2,3,4}:
    # K_dmm [[1,0],[i*m,1]] K_dmm^-1 = [[1,0],[m,1]], K_dmm [[1,i*m],[0,1]] K_dmm^-1 = [[1,-m],[0,1]]
    err_dmm = mp.mpf(0)
    dmm_rays = [
        (PI / 4, 1, 0, lambda z: mp.matrix([[1, 0], [m_dmm * mp.exp(I * z * z), 1]])),
        (3 * PI / 4, 1, 2, lambda z: mp.matrix([[1, -m_dmm / (1 - m_dmm**2) * mp.exp(-I * z * z)], [0, 1]])),
        (PI, 2, -2, lambda z: mp.matrix([[1 - m_dmm**2, 0], [0, 1 / (1 - m_dmm**2)]])),
        (-3 * PI / 4, -2, -1, lambda z: mp.matrix([[1, 0], [m_dmm / (1 - m_dmm**2) * mp.exp(I * z * z), 1]])),
        (-PI / 4, 0, -1, lambda z: mp.matrix([[1, -m_dmm * mp.exp(-I * z * z)], [0, 1]])),
    ]
    for th, sp_s, sm_s, Jfn in dmm_rays:
        z = rad * mp.exp(I * th)
        err_dmm = max(err_dmm, mat_inf_norm(P_dmm(sp_s, z) - P_dmm(sm_s, z) * Jfn(z)))
    assert err_dmm < mp.mpf("1e-30"), err_dmm

    # 3. [BorgheseJenkinsMcLaughlin2018] App. A, RHP A.1 (focusing, 4 rays, Sigma_3 removed!)
    r_bjm = mp.mpc("0.52", "0.61")
    p_bjm = mp.log(1 + abs(r_bjm) ** 2) / TWO_PI
    tau_bjm = abs(r_bjm)
    kap_bjm = mp.sqrt(mp.conj(r_bjm) / tau_bjm)
    L_bjm = mp.matrix([[mp.power(2, -I * p_bjm / 2) * kap_bjm, 0], [0, mp.power(2, I * p_bjm / 2) / kap_bjm]])
    R_bjm = mp.matrix([[1 / kap_bjm, 0], [0, kap_bjm]])

    def M_bjm(sec: int, zeta: mp.mpc, ang: mp.mpf) -> mp.matrix:
        zpow = mp.exp(I * p_bjm * (mp.log(abs(zeta)) + I * ang))
        return (
            L_bjm
            * Q_sector(sec, zeta / mp.sqrt(2), p_bjm, tau_bjm)
            * R_bjm
            * diag_exp_s3(I * zeta * zeta / 4)
            * mp.matrix([[zpow, 0], [0, 1 / zpow]])
        )

    # Check continuity across Sigma_3 = (-inf, 0) (disappearance of the 5th ray!)
    zeta_neg = rad * mp.exp(I * PI)
    err_bjm_s3 = mat_inf_norm(M_bjm(2, zeta_neg, PI) - M_bjm(-2, zeta_neg, -PI))
    assert err_bjm_s3 < mp.mpf("1e-30"), err_bjm_s3

    # Check 4-ray jumps (left-to-right on Sigma_2, Sigma_4; outward on Sigma_1, Sigma_5)
    err_bjm_j = mp.mpf(0)
    for th, sp_s, sm_s, Jfn in [
        (PI / 4, 1, 0, lambda z, zp: mp.matrix([[1, 0], [r_bjm * zp**2 * mp.exp(I * z * z / 2), 1]])),
        (3 * PI / 4, 1, 2, lambda z, zp: mp.matrix([[1, mp.conj(r_bjm) / (1 + abs(r_bjm) ** 2) * zp**(-2) * mp.exp(-I * z * z / 2)], [0, 1]])),
        (-3 * PI / 4, -2, -1, lambda z, zp: mp.matrix([[1, 0], [r_bjm / (1 + abs(r_bjm) ** 2) * zp**2 * mp.exp(I * z * z / 2), 1]])),
        (-PI / 4, 0, -1, lambda z, zp: mp.matrix([[1, mp.conj(r_bjm) * zp**(-2) * mp.exp(-I * z * z / 2)], [0, 1]])),
    ]:
        z = rad * mp.exp(I * th)
        zp = mp.exp(I * p_bjm * (mp.log(rad) + I * th))
        err_bjm_j = max(err_bjm_j, mat_inf_norm(M_bjm(sp_s, z, th) - M_bjm(sm_s, z, th) * Jfn(z, zp)))
    assert err_bjm_j < mp.mpf("1e-30"), err_bjm_j

    # Check M_bjm -> I as zeta -> inf with O(zeta^-1) decay
    e_bjm_25 = mat_inf_norm(M_bjm(0, mp.mpf(25) * mp.exp(I * mp.mpf("0.3")), mp.mpf("0.3")) - EYE2)
    e_bjm_50 = mat_inf_norm(M_bjm(0, mp.mpf(50) * mp.exp(I * mp.mpf("0.3")), mp.mpf("0.3")) - EYE2)
    assert e_bjm_50 < mp.mpf("4e-2") and abs(e_bjm_25 / e_bjm_50 - 2) < mp.mpf("0.1"), (e_bjm_25, e_bjm_50)

    # 4. [DeiftZhou1993] §4, (4.18)-(4.21) (defocusing, folded onto R)
    r0_dz = mp.mpc("0.45", "0.28")
    nu_dz = -mp.log(1 - abs(r0_dz) ** 2) / TWO_PI
    tau_dz = I * abs(r0_dz)
    kap_dz = mp.sqrt(I * mp.conj(r0_dz) / abs(r0_dz))
    L_dz = mp.matrix([[mp.power(2, I * nu_dz / 2) * kap_dz, 0], [0, mp.power(2, -I * nu_dz / 2) / kap_dz]])
    R_dz = mp.matrix([[1 / kap_dz, 0], [0, kap_dz]])

    def Psi_dz(side: str, z: mp.mpc) -> mp.matrix:
        # Analytically continue Q^(1) to C^+ and Q^(-1) to C^-
        sec = 1 if side == "+" else -1
        return L_dz * Q_sector(sec, z / mp.sqrt(2), -nu_dz, tau_dz) * R_dz

    # Jump across R (oriented left-to-right: + is C^+, - is C^-):
    # On R_+: Q^(1) = Q^(0) J_1 = Q^(-1) J_5 J_1 -> Psi_+ = Psi_- (J_5^{def} J_1^{def})
    J_R_dz = mp.matrix([[1, -mp.conj(r0_dz)], [0, 1]]) * mp.matrix([[1, 0], [r0_dz, 1]])
    # Check it is the exact same jump on both R_+ and R_-!
    err_dz = mp.mpf(0)
    for x in [mp.mpf("-2.3"), mp.mpf("-0.7"), mp.mpf("0.7"), mp.mpf("2.3")]:
        err_dz = max(err_dz, mat_inf_norm(Psi_dz("+", x) - Psi_dz("-", x) * J_R_dz))
    assert err_dz < mp.mpf("1e-30"), err_dz

    # Check normalization of H(z) = Psi_dz(z) exp(i*z^2/4 * sigma_3) at z = +/- i*30
    for side, ang in [("+", PI / 2), ("-", -PI / 2)]:
        z_big = mp.mpf(30) * mp.exp(I * ang)
        H_z = Psi_dz(side, z_big) * diag_exp_s3(I * z_big * z_big / 4)
        z_pow = mp.exp(-I * nu_dz * (mp.log(30) + I * ang))
        err_dz_inf = mat_inf_norm(H_z * mp.matrix([[z_pow, 0], [0, 1 / z_pow]]) - EYE2)
        assert err_dz_inf < mp.mpf("5e-2"), err_dz_inf

    print(
        f"[lit-equiv] Miller2018={mp.nstr(err_mil,3)}, DMM2019={mp.nstr(err_dmm,3)}, "
        f"BJM2018(s3={mp.nstr(err_bjm_s3,3)}, 4ray={mp.nstr(err_bjm_j,3)}), "
        f"DZ1993(R={mp.nstr(err_dz,3)})"
    )


def main() -> None:
    check_symbolic_identities()
    check_generic_complex_case(mp.mpc("0.31", "0.24"), +1, "complex p=0.31+0.24i (+tau)")
    check_generic_complex_case(mp.mpc("-0.18", "0.43"), -1, "complex p=-0.18+0.43i (-tau)")
    check_generic_complex_case(mp.mpf("0.11"), +1, "real p=0.11 (focusing)")
    check_conjugation_and_schwarz()
    check_literature_equivalences()
    print("ALL CHECKS PASSED: Chapter 16 (03-parabolic-cylinder) Parabolic Cylinder Parametrix")


if __name__ == "__main__":
    main()
