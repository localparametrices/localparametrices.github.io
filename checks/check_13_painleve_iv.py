"""Verification script for Chapter 13: Painleve IV Local Parametrix.

Checks against chapters/13-painleve-iv/painleve_iv_parametrix.tex:
(a) 5-ray cyclic monodromy matrix M = J1 J2 J3 J4 J5, trace manifold equation,
    FIKN canonical Stokes rearrangement, special slices (nu=0, Weber, focusing-NLS),
    and local resonant Frobenius factor L_0(xi).
(b) Lax pair (A, B) extracted from asymptotic expansion I + Psi1/xi + Psi2/xi^2 + Psi3/xi^3,
    explicit (b, c, z, u, v), algebraic integrals, Jimbo-Miwa rotation, and spectral invariant.
(c) Zero-curvature compatibility -> 5-ODE system -> canonical Painleve IV (DLMF 32.2.4)
    with exact (alpha_IV, beta_IV) = (2*kappa - 1, -8*nu^2) (residual literally 0),
    dual rotation, Hamiltonians H_IV & H_JM, tau-function derivative sigma_IV, and sigma-form.
(d) Exact rational solutions (-2t, -2t/3, 1/t, -2t - 1/t), Riccati/Weber curve
    beta_IV = -2*(1 + eps*alpha_IV)^2, erfc/erfi families, 45-digit Weber function check,
    and 45-digit contour-integral check of the kappa=nu=1/2 erfc RHP realization.
(e) nu = 0 shift reduction to Chapter 3 Parabolic Cylinder parametrix at mp.mp.dps = 45
    (all 5 ray jumps, cross-cut Im(s)!=0 continuity, det=1, Psi1/Psi2 asymptotics,
    Lax pair ODEs in xi and s, Schwarz symmetry for real s).
(f) v = zeta + sqrt(2)*s*t^(-1/2) gluing jump cancellation, phase identity, B=UDL,
    exact E(lam) cancellation against Delta(lam)^(-s3), C_0 monodromy & Schwarz symmetry,
    positive definiteness of J5*J1, and uniform boundedness of E(lam) on partial D_L.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I_MP = mp.j
PI_MP = mp.pi
TWO_PI_MP = 2 * PI_MP
SIGMA1_MP = mp.matrix([[0, 1], [1, 0]])
SIGMA2_MP = mp.matrix([[0, -I_MP], [I_MP, 0]])
SIGMA3_MP = mp.matrix([[1, 0], [0, -1]])
EYE2_MP = mp.eye(2)

I_SP = sp.I
PI_SP = sp.pi
S3_SP = sp.Matrix([[1, 0], [0, -1]])
ID2_SP = sp.eye(2)


def expr_zero(e, note: str = "") -> None:
    val = sp.simplify(sp.cancel(sp.expand(e)))
    assert val == 0, f"Expression nonzero{note}: {val}"


def mat_zero(M: sp.Matrix, note: str = "") -> None:
    for r in range(M.rows):
        for c in range(M.cols):
            expr_zero(M[r, c], f"{note} ({r},{c})")


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def mat_conj(M: mp.matrix) -> mp.matrix:
    return mp.matrix([[mp.conj(M[r, c]) for c in range(M.cols)] for r in range(M.rows)])


def wrap_angle(theta: mp.mpf) -> mp.mpf:
    while theta <= -PI_MP:
        theta += TWO_PI_MP
    while theta > PI_MP:
        theta -= TWO_PI_MP
    return theta


def check_a_monodromy() -> None:
    print("[a] Checking 5-ray cyclic monodromy trace relation, FIKN form, and Frobenius L_0...")
    s1, s2, s4, s5, kappa, nu, c0, xi = sp.symbols("s1 s2 s4 s5 kappa nu c0 xi")
    q = sp.exp(2 * I_SP * PI_SP * kappa)

    J1 = sp.Matrix([[1, 0], [s1, 1]])
    J2 = sp.Matrix([[1, s2], [0, 1]])
    J3 = sp.Matrix([[q, 0], [0, 1 / q]])
    J4 = sp.Matrix([[1, 0], [s4, 1]])
    J5 = sp.Matrix([[1, s5], [0, 1]])

    for k, Jk in zip([1, 2, 3, 4, 5], [J1, J2, J3, J4, J5]):
        expr_zero(Jk.det() - 1, f" det(J{k})-1")

    M = J1 * J2 * J3 * J4 * J5
    M_exp = sp.Matrix([
        [q + s2 * s4 / q, q * s5 + s2 * (1 + s4 * s5) / q],
        [s1 * q + s4 * (1 + s1 * s2) / q, s1 * s5 * q + (1 + s1 * s2) * (1 + s4 * s5) / q],
    ])
    mat_zero(M - M_exp, " M entries")
    expr_zero(M.det() - 1, " det(M)-1")

    tr_piv = q * (1 + s1 * s5) + ((1 + s1 * s2) * (1 + s4 * s5) + s2 * s4) / q
    expr_zero(M.trace() - tr_piv, " Tr(M) manifold equation")

    # FIKN canonical Stokes rearrangement
    st1, st2, st3, st4 = s1, s2, s4 / (q ** 2), s5 * (q ** 2)
    S1 = sp.Matrix([[1, 0], [st1, 1]])
    S2 = sp.Matrix([[1, st2], [0, 1]])
    S3 = sp.Matrix([[1, 0], [st3, 1]])
    S4 = sp.Matrix([[1, st4], [0, 1]])
    mat_zero(M - S1 * S2 * S3 * S4 * J3, " FIKN Stokes factorization")
    tr_fikn = q * (1 + st2 * st3) + (1 + st1 * st2 + st3 * st4 + st1 * st4 + st1 * st2 * st3 * st4) / q
    expr_zero(tr_piv - tr_fikn, " FIKN trace identity")

    # nu = 0 trivial-monodromy slice: M = I
    M_nu0 = M.subs({s2: -q * s5, s4: -q * s1}).subs({s5: (1 / q - 1) / s1})
    mat_zero(M_nu0 - ID2_SP, " nu=0 trivial monodromy M=I")

    # Weber upper-triangular slice s1 = s4 = 0
    M_web = M.subs({s1: 0, s4: 0})
    expr_zero(M_web.trace() - (q + 1 / q), " Weber slice trace")

    # Focusing-NLS real slice: s2 = s4 = 0, s1 = s5 = m, q = 1/DR
    y, th = sp.symbols("y th", real=True)
    DL = sp.sqrt(1 + y ** 2) + sp.cos(2 * th) * y
    DR = sp.sqrt(1 + y ** 2) - sp.cos(2 * th) * y
    m = sp.sin(2 * th) * y
    tr_gmm = tr_piv.subs({s1: m, s5: m, s2: 0, s4: 0, q: 1 / DR})
    expr_zero(sp.trigsimp(tr_gmm - (DL + DR)), " GMM trace = DL+DR")
    expr_zero(sp.trigsimp(tr_gmm - 2 * sp.sqrt(1 + y ** 2)), " GMM trace = 2*sqrt(1+y^2)")

    # Local Frobenius factor L_0(xi) logarithmic derivative
    L0 = sp.Matrix([[xi ** nu, c0 * xi ** nu * sp.log(xi)], [0, xi ** (-nu)]])
    expr_zero(L0.det() - 1, " det(L0)-1")
    dL0 = (sp.diff(L0, xi) * L0.inv()).applyfunc(lambda e: sp.powsimp(sp.expand(e)))
    expected_dL0 = sp.Matrix([[nu / xi, c0 * xi ** (2 * nu - 1)], [0, -nu / xi]])
    mat_zero((dL0 - expected_dL0).applyfunc(lambda e: sp.powsimp(sp.expand(e))), " (d_xi L0) L0^{-1}")
    print("    PASSED (all residuals = 0).")


def check_b_lax_from_asymptotics() -> None:
    print("[b] Checking Lax pair (A, B) from asymptotic expansion Psi1, Psi2...")
    s, kappa, nu, eps, xi, lam, ts = sp.symbols("s kappa nu eps xi lam ts")
    p11, p12, p21 = sp.symbols("p11 p12 p21")
    p11d, p12d, p21d = sp.symbols("p11d p12d p21d")
    q11, q12, q21, q22 = sp.symbols("q11 q12 q21 q22")
    r11, r12, r21, r22 = sp.symbols("r11 r12 r21 r22")

    Psi1 = sp.Matrix([[p11, p12], [p21, -p11]])
    Psi1d = sp.Matrix([[p11d, p12d], [p21d, -p11d]])
    Psi2 = sp.Matrix([[q11, q12], [q21, q22]])
    Psi3 = sp.Matrix([[r11, r12], [r21, r22]])

    def trunc(M: sp.Matrix, deg: int) -> sp.Matrix:
        def _t(e):
            if e == 0:
                return sp.Integer(0)
            p = sp.Poly(sp.expand(e), eps)
            return sp.expand(sum(c * eps ** k for (k,), c in p.terms() if k <= deg))
        return M.applyfunc(_t)

    X = Psi1 * eps + Psi2 * eps ** 2 + Psi3 * eps ** 3
    M = ID2_SP + X
    M_inv = trunc(ID2_SP - X + X * X - X * X * X, 3)
    mat_zero(trunc(M * M_inv - ID2_SP, 3), " M * M_inv mod eps^4")

    det_p = sp.Poly(sp.expand(M.det() - 1), eps)
    expr_zero(det_p.coeff_monomial(eps), " det coeff eps^1")
    expr_zero(det_p.coeff_monomial(eps ** 2).subs(q22, -q11 + p11 ** 2 + p12 * p21), " det coeff eps^2")

    # A = (d_xi M + M*(-I/eps - I*s - kappa*eps)*s3)*M_inv, d_xi = -eps^2 d_eps
    dM_dxi = -eps ** 2 * sp.diff(M, eps)
    A_raw = (dM_dxi + M * (-I_SP / eps - I_SP * s - kappa * eps) * S3_SP) * M_inv
    A_cm1 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 0))
    A_c0 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 1))
    A_c1 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 2))

    # B = (d_s M + M*(-I/eps)*s3)*M_inv
    B_raw = (Psi1d * eps + M * (-I_SP / eps) * S3_SP) * M_inv
    B_cm1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 0))
    B_c0 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 1))
    B_c1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 2))

    comm1 = S3_SP * Psi1 - Psi1 * S3_SP
    comm2 = S3_SP * Psi2 - Psi2 * S3_SP
    B0 = I_SP * comm1
    A0 = -I_SP * s * S3_SP + B0
    Am1 = -kappa * S3_SP + I_SP * s * comm1 + I_SP * comm2 - I_SP * comm1 * Psi1

    mat_zero(A_cm1 + I_SP * S3_SP, " A_1 = -I*s3")
    mat_zero(A_c0 - A0, " A_0")
    mat_zero(A_c1 - Am1, " A_{-1}")
    mat_zero(B_cm1 + I_SP * S3_SP, " B_1 = -I*s3")
    mat_zero(B_c0 - B0, " B_0")
    mat_zero(B_c1 - (Psi1d + I_SP * comm2 - I_SP * comm1 * Psi1), " B coeff eps^1")

    # Explicit component formulas (b, c, z, u, v)
    b_e = 2 * I_SP * p12
    c_e = -2 * I_SP * p21
    z_e = -kappa - 2 * I_SP * p12 * p21
    u_e = 2 * I_SP * (s * p12 + q12 + p11 * p12)
    v_e = -2 * I_SP * (s * p21 + q21 - p11 * p21)
    mat_zero(B0 - sp.Matrix([[0, b_e], [c_e, 0]]), " B0 entries")
    mat_zero(Am1 - sp.Matrix([[z_e, u_e], [v_e, -z_e]]), " A_{-1} entries")
    expr_zero(b_e * c_e - 2 * I_SP * (z_e + kappa), " b*c = 2*I*(z+kappa)")

    # Psi1' = 0 condition from B_c1 = 0
    sub_p1d = {
        p11d: 2 * I_SP * p12 * p21,
        p12d: -2 * I_SP * (q12 + p11 * p12),
        p21d: 2 * I_SP * (q21 - p11 * p21),
    }
    mat_zero(B_c1.subs(sub_p1d), " B_c1 == 0 under Psi1'")
    mat_zero(Am1 - (-kappa * S3_SP + s * B0 - Psi1d.subs(sub_p1d)), " A_{-1} = -kappa*s3 + s*B0 - Psi1'")

    # Check exact spectral rotation xi = om*lam, s = om*ts (om = exp(I*pi/4))
    om = (1 + I_SP) / sp.sqrt(2)
    bt, ct = om * b_e, om * c_e
    A_rot = om * (-I_SP * (om * lam + om * ts) * S3_SP + B0 + Am1 / (om * lam))
    A_til = (lam + ts) * S3_SP + sp.Matrix([[0, bt], [ct, 0]]) + Am1 / lam
    mat_zero(A_rot - A_til, " rotated A_til")
    expr_zero(bt * ct + 2 * (z_e + kappa), " bt*ct = -2*(z+kappa)")

    # Check -2*ts - (d p12 / d ts) / p12 == -2*u / bt
    dp12_dts = om * p12d.subs(sub_p1d)
    expr_zero(
        sp.cancel((-2 * ts - dp12_dts / p12 - (-2 * u_e / bt)).subs(s, om * ts)),
        " w(ts) = -2*ts - d(log p12)/dts",
    )

    # Check 1/2 Tr(A^2) and 1/2 Tr(A_til^2)
    expr_zero(
        sp.cancel(
            (A_til * A_til).trace() / 2
            - ((lam + ts) ** 2 - 2 * kappa + (bt * v_e + ct * u_e + 2 * ts * z_e) / lam + (z_e ** 2 + u_e * v_e) / lam ** 2)
        ),
        " 1/2 Tr(A_til^2)",
    )
    print("    PASSED (all residuals = 0).")


def check_c_zero_curvature_and_piv() -> None:
    print("[c] Checking zero-curvature Lax pair -> DLMF (32.2.4), Hamiltonian & sigma-form...")
    xi, s, lam, ts, kappa, nu = sp.symbols("xi s lam ts kappa nu")
    om = (1 + I_SP) / sp.sqrt(2)

    b = sp.Function("b")(s)
    c = sp.Function("c")(s)
    z = sp.Function("z")(s)
    u = sp.Function("u")(s)
    v = sp.Function("v")(s)

    B0 = sp.Matrix([[0, b], [c, 0]])
    Am1 = sp.Matrix([[z, u], [v, -z]])
    A = -I_SP * (xi + s) * S3_SP + B0 + Am1 / xi
    B = -I_SP * xi * S3_SP + B0

    ZC = sp.diff(A, s) - sp.diff(B, xi) + (A * B - B * A)
    ZC_poly = (ZC * xi).applyfunc(sp.expand)
    subs_5ode = {
        sp.diff(b, s): 2 * I_SP * s * b - 2 * I_SP * u,
        sp.diff(c, s): -2 * I_SP * s * c + 2 * I_SP * v,
        sp.diff(z, s): b * v - c * u,
        sp.diff(u, s): -2 * b * z,
        sp.diff(v, s): 2 * c * z,
    }
    mat_zero(ZC_poly.subs(subs_5ode), " zero curvature in (xi, s)")
    expr_zero(sp.diff(z ** 2 + u * v, s).subs(subs_5ode), " d(z^2+uv)/ds = 0")
    expr_zero(sp.diff(b * c - 2 * I_SP * z, s).subs(subs_5ode), " d(bc-2iz)/ds = 0")

    # Rotated system in ts = exp(-I*pi/4)*s
    bt = sp.Function("bt")(ts)
    ct = sp.Function("ct")(ts)
    zt = sp.Function("zt")(ts)
    ut = sp.Function("ut")(ts)
    vt = sp.Function("vt")(ts)
    B0t = sp.Matrix([[0, bt], [ct, 0]])
    Am1t = sp.Matrix([[zt, ut], [vt, -zt]])
    At = (lam + ts) * S3_SP + B0t + Am1t / lam
    Bt = lam * S3_SP + B0t
    ZCt = ((sp.diff(At, ts) - sp.diff(Bt, lam) + (At * Bt - Bt * At)) * lam).applyfunc(sp.expand)
    subs_5jm = {
        sp.diff(bt, ts): -2 * ts * bt + 2 * ut,
        sp.diff(ct, ts): 2 * ts * ct - 2 * vt,
        sp.diff(zt, ts): bt * vt - ct * ut,
        sp.diff(ut, ts): -2 * bt * zt,
        sp.diff(vt, ts): 2 * ct * zt,
    }
    mat_zero(ZCt.subs(subs_5jm), " zero curvature in (lam, ts)")
    expr_zero(sp.diff(zt ** 2 + ut * vt, ts).subs(subs_5jm), " d(zt^2+ut*vt)/dts = 0")
    expr_zero(sp.diff(bt * ct + 2 * zt, ts).subs(subs_5jm), " d(bt*ct+2zt)/dts = 0")

    # Eliminate to w(ts) = -2*ut/bt and verify DLMF (32.2.4)
    w = sp.Function("w")(ts)
    p = sp.Function("p")(ts)
    P = sp.Function("P")(ts)

    dw_from_lax = sp.diff(-2 * ut / bt, ts).subs(subs_5jm)
    sub_alg = {ut: -bt * w / 2, vt: -2 * (nu ** 2 - zt ** 2) / (bt * w), ct: -2 * (zt + kappa) / bt}
    expr_zero(dw_from_lax.subs(sub_alg) - (w ** 2 + 2 * ts * w + 4 * zt), " dw/dts")
    dz_from_lax = subs_5jm[sp.diff(zt, ts)].subs(sub_alg)
    expr_zero(dz_from_lax - (2 * (zt ** 2 - nu ** 2) / w - (zt + kappa) * w), " dz/dts")

    z_sol = (sp.diff(w, ts) - w ** 2 - 2 * ts * w) / 4
    dz_rhs = 2 * (z_sol ** 2 - nu ** 2) / w - (z_sol + kappa) * w
    piv_from_lax = sp.diff(z_sol, ts) - dz_rhs
    alpha_IV = 2 * kappa - 1
    beta_IV = -8 * nu ** 2
    piv_std = sp.diff(w, ts, 2) - (
        sp.diff(w, ts) ** 2 / (2 * w)
        + sp.Rational(3, 2) * w ** 3
        + 4 * ts * w ** 2
        + 2 * (ts ** 2 - alpha_IV) * w
        + beta_IV / w
    )
    expr_zero(sp.cancel(4 * piv_from_lax - piv_std), " DLMF (32.2.4) exact equivalence")

    # Dual rotation symmetry: w(ts) = -I * wh(sh) with sh = I * ts (d/dts = I * d/dsh)
    sh = sp.Symbol("sh")
    wh_f = sp.Function("wh")(sh)
    w_d = -I_SP * wh_f
    dw_d = I_SP * sp.diff(w_d, sh)
    ddw_d = I_SP * sp.diff(dw_d, sh)
    piv_std_d = ddw_d - (
        dw_d ** 2 / (2 * w_d)
        + sp.Rational(3, 2) * w_d ** 3
        + 4 * (-I_SP * sh) * w_d ** 2
        + 2 * ((-I_SP * sh) ** 2 - alpha_IV) * w_d
        + beta_IV / w_d
    )
    piv_dual = sp.diff(wh_f, sh, 2) - (
        sp.diff(wh_f, sh) ** 2 / (2 * wh_f)
        + sp.Rational(3, 2) * wh_f ** 3
        + 4 * sh * wh_f ** 2
        + 2 * (sh ** 2 - (1 - 2 * kappa)) * wh_f
        + (-8 * nu ** 2) / wh_f
    )
    expr_zero(sp.cancel(piv_std_d / I_SP - piv_dual), " dual rotation (1-2*kappa, -8*nu^2)")

    # Hamiltonian H_IV(w, p, ts) and canonical Jimbo-Miwa H_JM(w, P, ts)
    H_IV = 2 * w * p ** 2 + (w ** 2 + 2 * ts * w - 4 * nu) * p + (kappa - nu) * w
    expr_zero(H_IV.subs(p, (zt + nu) / w) - (bt * vt + ct * ut + 2 * ts * zt + 2 * nu * ts).subs(sub_alg), " H_IV expr")
    dw_ham = sp.diff(H_IV, p)
    dp_ham = -sp.diff(H_IV, w)
    expr_zero(dw_ham.subs(p, (zt + nu) / w) - (w ** 2 + 2 * ts * w + 4 * zt), " dw = dH_IV/dp")
    dz_rhs_zt = 2 * (zt ** 2 - nu ** 2) / w - (zt + kappa) * w
    dp_from_z = dz_rhs_zt / w - (zt + nu) * (w ** 2 + 2 * ts * w + 4 * zt) / w ** 2
    expr_zero(dp_from_z - dp_ham.subs(p, (zt + nu) / w), " dp = -dH_IV/dw")

    theta0 = 2 * nu
    theta_inf = kappa - nu - 1
    H_JM = 2 * w * P ** 2 - (w ** 2 + 2 * ts * w + 2 * theta0) * P + (theta0 + theta_inf) * w
    expr_zero(H_JM.subs(P, p + w / 2 + ts) - (H_IV - w - 4 * nu * ts), " H_JM canonical shift")
    expr_zero(alpha_IV - (2 * theta_inf + theta0 + 1), " alpha_IV from theta0,theta_inf")
    expr_zero(beta_IV + 2 * theta0 ** 2, " beta_IV from theta0")
    dw_jm = sp.diff(H_JM, P)
    dP_jm = -sp.diff(H_JM, w)
    expr_zero(dw_jm.subs(P, p + w / 2 + ts) - dw_ham, " dw = dH_JM/dP")
    expr_zero(dP_jm.subs(P, p + w / 2 + ts) - (dp_ham + dw_ham / 2 + 1), " dP = -dH_JM/dw")

    # H_JM sigma-form
    subs_jm = {sp.diff(w, ts): dw_jm, sp.diff(P, ts): dP_jm}
    zeta_jm = H_JM
    dzeta_jm = sp.diff(zeta_jm, ts).subs(subs_jm)
    expr_zero(dzeta_jm + 2 * w * P, " dH_JM/dts = -2wP")
    ddzeta_jm = sp.diff(dzeta_jm, ts).subs(subs_jm)
    expr_zero(
        ddzeta_jm ** 2 - (4 * (ts * dzeta_jm - zeta_jm) ** 2 - 4 * dzeta_jm * (dzeta_jm + 2 * theta0) * (dzeta_jm + 2 * theta0 + 2 * theta_inf)),
        " H_JM sigma-form",
    )

    # Tau-function derivative sigma_IV and its sigma-form
    sig_IV = H_IV + 2 * (kappa - nu) * ts
    expr_zero(sig_IV - (H_JM.subs(P, p + w / 2 + ts) + w + 2 * (kappa + nu) * ts), " sigma_IV = H_JM + w + 2(k+n)ts")
    subs_ham = {sp.diff(w, ts): dw_ham, sp.diff(p, ts): dp_ham}
    dsig = sp.diff(sig_IV, ts).subs(subs_ham)
    expr_zero(dsig.subs(p, (zt + nu) / w) - 2 * (zt + kappa), " d(sigma_IV)/dts = 2(z+kappa)")
    ddsig = sp.diff(dsig, ts).subs(subs_ham)
    expr_zero(
        ddsig ** 2 - (4 * (ts * dsig - sig_IV) ** 2 - 4 * dsig * (dsig - 2 * kappa - 2 * nu) * (dsig - 2 * kappa + 2 * nu)),
        " sigma_IV ODE",
    )
    print("    PASSED (all residuals = 0).")


def check_d_special_solutions() -> None:
    print("[d] Checking rational, Riccati/Weber, erfc/erfi solutions & erfc RHP integral...")
    t, alpha, C1, C2 = sp.symbols("t alpha C1 C2")
    w = sp.Function("w")(t)
    phi = sp.Function("phi")(t)

    def piv_res(expr, a, b):
        return sp.diff(expr, t, 2) - (
            sp.diff(expr, t) ** 2 / (2 * expr)
            + sp.Rational(3, 2) * expr ** 3
            + 4 * t * expr ** 2
            + 2 * (t ** 2 - a) * expr
            + b / expr
        )

    # Four rational solutions
    for sol, a, b, name in [
        (-2 * t, 0, -2, "-2t"),
        (-sp.Rational(2, 3) * t, 0, -sp.Rational(2, 9), "-2t/3"),
        (1 / t, 2, -2, "1/t"),
        (-2 * t - 1 / t, 1, -8, "-2t-1/t"),
    ]:
        expr_zero(piv_res(sol, a, b), f" rational {name}")

    # Riccati/Weber branches eps = +1 and eps = -1
    dw_plus = w ** 2 + 2 * t * w - 2 * (1 + alpha)
    expr_zero(
        (sp.diff(dw_plus, t).subs(sp.diff(w, t), dw_plus))
        - (dw_plus ** 2 / (2 * w) + sp.Rational(3, 2) * w ** 3 + 4 * t * w ** 2 + 2 * (t ** 2 - alpha) * w - 2 * (1 + alpha) ** 2 / w),
        " Riccati eps=+1",
    )
    w_lin_p = -2 * t - sp.diff(phi, t) / phi
    expr_zero(
        (sp.diff(w_lin_p, t) - (w_lin_p ** 2 + 2 * t * w_lin_p - 2 * (1 + alpha)))
        .subs(sp.diff(phi, t, 2), -2 * t * sp.diff(phi, t) + 2 * alpha * phi),
        " linearization eps=+1",
    )

    dw_minus = -w ** 2 - 2 * t * w + 2 * (alpha - 1)
    expr_zero(
        (sp.diff(dw_minus, t).subs(sp.diff(w, t), dw_minus))
        - (dw_minus ** 2 / (2 * w) + sp.Rational(3, 2) * w ** 3 + 4 * t * w ** 2 + 2 * (t ** 2 - alpha) * w - 2 * (1 - alpha) ** 2 / w),
        " Riccati eps=-1",
    )
    w_lin_m = sp.diff(phi, t) / phi
    expr_zero(
        (sp.diff(w_lin_m, t) - (-w_lin_m ** 2 - 2 * t * w_lin_m + 2 * (alpha - 1)))
        .subs(sp.diff(phi, t, 2), -2 * t * sp.diff(phi, t) + 2 * (alpha - 1) * phi),
        " linearization eps=-1",
    )

    # Exact erfc (alpha=0, beta=-2) and erfi (alpha=-1, beta=0) families
    phi_erfc = C1 + C2 * sp.erfc(t)
    w_erfc = -2 * t - sp.diff(phi_erfc, t) / phi_erfc
    expr_zero(piv_res(w_erfc, 0, -2), " erfc family (0, -2)")

    phi_erfi = sp.exp(-t ** 2) * (C1 + C2 * sp.erfi(t))
    w_erfi = -2 * t - sp.diff(phi_erfi, t) / phi_erfi
    expr_zero(piv_res(w_erfi, -1, 0), " erfi family (-1, 0)")

    # 45-digit numerical check of general Weber function solution (eps=+1)
    a_num = mp.mpc("0.37", "-0.21")
    b_num = -2 * (1 + a_num) ** 2
    c1_n, c2_n = mp.mpc("1.2", "0"), mp.mpc("0.7", "-0.4")
    t_num = mp.mpc("0.8", "0.3")

    def w_weber(z):
        ph = mp.exp(-z * z / 2) * (c1_n * mp.pcfd(-1 - a_num, mp.sqrt(2) * z) + c2_n * mp.pcfd(-1 - a_num, -mp.sqrt(2) * z))
        dph = mp.diff(
            lambda u: mp.exp(-u * u / 2) * (c1_n * mp.pcfd(-1 - a_num, mp.sqrt(2) * u) + c2_n * mp.pcfd(-1 - a_num, -mp.sqrt(2) * u)),
            z,
        )
        return -2 * z - dph / ph

    wv = w_weber(t_num)
    dwv = mp.diff(w_weber, t_num)
    ddwv = mp.diff(w_weber, t_num, 2)
    web_res = abs(ddwv - (dwv ** 2 / (2 * wv) + mp.mpf("1.5") * wv ** 3 + 4 * t_num * wv ** 2 + 2 * (t_num ** 2 - a_num) * wv + b_num / wv))
    assert web_res < mp.mpf("1e-30"), f"Weber residual too large: {web_res}"

    # 45-digit check of explicit kappa=nu=1/2 erfc RHP contour integral
    C0 = mp.mpc("0.7", "0.2")
    s5 = mp.mpc("1.3", "-0.4")
    ts_n = mp.mpc("0.6", "0.1")
    om_n = mp.exp(I_MP * PI_MP / 4)
    s_n = om_n * ts_n
    eps_n = mp.mpf("0.5")

    def tau_of(x):
        return mp.exp(-I_MP * PI_MP / 4) * (x - I_MP * eps_n)

    dtau = mp.exp(-I_MP * PI_MP / 4)
    G0 = (s5 / (TWO_PI_MP * I_MP)) * mp.quad(
        lambda x: mp.exp(-I_MP * (tau_of(x) ** 2 + 2 * s_n * tau_of(x))) / tau_of(x) * dtau,
        [-20, 0, 20],
    )
    G1 = (s5 / (TWO_PI_MP * I_MP)) * mp.quad(
        lambda x: mp.exp(-I_MP * (tau_of(x) ** 2 + 2 * s_n * tau_of(x))) / (tau_of(x) ** 2) * dtau,
        [-20, 0, 20],
    )
    err_G0 = abs(G0 - (s5 / 2) * mp.erfc(ts_n))
    f0 = C0 - (s5 / 2) * mp.erfc(ts_n)
    df0_ds = mp.exp(-I_MP * PI_MP / 4) * (s5 / mp.sqrt(PI_MP)) * mp.exp(-ts_n ** 2)
    g0 = f0 + G0
    err_g0 = abs(g0 - C0)
    err_G1 = abs(G1 - (-df0_ds - 2 * I_MP * s_n * (g0 - f0)))
    bt_n = 2 * I_MP * om_n * f0
    u_from_g = 2 * I_MP * s_n * g0 + G1
    u_from_b = (2 * I_MP * om_n * (s5 / mp.sqrt(PI_MP)) * mp.exp(-ts_n ** 2) + 2 * ts_n * bt_n) / 2
    err_u = abs(u_from_g - u_from_b)
    err_y = abs(-2 * u_from_g / bt_n - (-2 * ts_n - (s5 / mp.sqrt(PI_MP)) * mp.exp(-ts_n ** 2) / f0))
    assert max(err_G0, err_g0, err_G1, err_u, err_y) < mp.mpf("1e-32"), (err_G0, err_g0, err_G1, err_u, err_y)

    # Verify corrected nu = +1/2 factorization Psi = H0 * xi^{+1/2 s3} * C0
    xi_t = mp.mpc("0.3", "0.25")
    g_xi = f0 + (s5 / (TWO_PI_MP * I_MP)) * mp.quad(
        lambda x: mp.exp(-I_MP * (tau_of(x) ** 2 + 2 * s_n * tau_of(x))) / (tau_of(x) - xi_t) * dtau,
        [-20, 0, 20],
    )
    th_t = I_MP * (xi_t ** 2 + 2 * s_n * xi_t) / 2
    C0_mat = mp.matrix([[0, 1], [-1, -C0]])
    H0_mat = mp.matrix([
        [(g_xi - C0 * mp.exp(-2 * th_t)) / xi_t * mp.exp(th_t), -mp.exp(-th_t)],
        [mp.exp(th_t), 0],
    ])
    L0_mat = mp.matrix([[mp.sqrt(xi_t), 0], [0, 1 / mp.sqrt(xi_t)]])
    Psi_rhs = H0_mat * L0_mat * C0_mat
    Psi_lhs = mp.matrix([[1, g_xi / xi_t], [0, 1]]) * mp.matrix([[1 / mp.sqrt(xi_t), 0], [0, mp.sqrt(xi_t)]]) * mp.matrix([[mp.exp(-th_t), 0], [0, mp.exp(th_t)]])
    err_erfc_fac = max(abs(Psi_rhs[i, j] - Psi_lhs[i, j]) for i in range(2) for j in range(2))
    assert err_erfc_fac < mp.mpf("1e-40") and abs(mp.det(H0_mat) - 1) < mp.mpf("1e-40")

    # Verify erfc C1=0 large-ts expansion: ts^-1 - ts^-3 + (5/2) ts^-5 + O(ts^-7)
    ts_big = mp.mpf("20")
    w_erfc_big = -2 * ts_big + (2 / mp.sqrt(PI_MP)) * mp.exp(-ts_big ** 2) / mp.erfc(ts_big)
    w_lead = 1 / ts_big - 1 / ts_big ** 3 + mp.mpf("2.5") / ts_big ** 5
    err_erfc_asy = abs(w_erfc_big - w_lead) * ts_big ** 7
    assert err_erfc_asy < mp.mpf("15"), err_erfc_asy
    print(f"    PASSED (weber_res={mp.nstr(web_res, 3)}, erfc_rhp_max={mp.nstr(max(err_G0, err_g0, err_G1, err_u, err_y), 3)}, fac={mp.nstr(err_erfc_fac, 3)}, erfc_asy_rem={mp.nstr(err_erfc_asy, 4)}).")


def pc_psi_sector(sec: int, z: mp.mpc, nu_pc: mp.mpf, b12: mp.mpc, b21: mp.mpc) -> mp.matrix:
    """Chapter 3 Theorem 3.6 parabolic cylinder parametrix (sectors 1..5 = Omega_1..Omega_5)."""
    w1 = mp.exp(-I_MP * PI_MP / 4) * z
    w2 = mp.exp(3 * I_MP * PI_MP / 4) * z
    w3 = mp.exp(-3 * I_MP * PI_MP / 4) * z
    w4 = mp.exp(I_MP * PI_MP / 4) * z
    f1 = mp.exp(-PI_MP * nu_pc / 4) * mp.matrix([
        [mp.pcfd(I_MP * nu_pc, w1)],
        [mp.exp(-3 * I_MP * PI_MP / 4) * b21 * mp.pcfd(I_MP * nu_pc - 1, w1)],
    ])
    f2 = mp.exp(3 * PI_MP * nu_pc / 4) * mp.matrix([
        [mp.pcfd(I_MP * nu_pc, w2)],
        [-mp.exp(-3 * I_MP * PI_MP / 4) * b21 * mp.pcfd(I_MP * nu_pc - 1, w2)],
    ])
    g1 = mp.exp(3 * PI_MP * nu_pc / 4) * mp.matrix([
        [-mp.exp(3 * I_MP * PI_MP / 4) * b12 * mp.pcfd(-I_MP * nu_pc - 1, w3)],
        [mp.pcfd(-I_MP * nu_pc, w3)],
    ])
    g2 = mp.exp(-PI_MP * nu_pc / 4) * mp.matrix([
        [mp.exp(3 * I_MP * PI_MP / 4) * b12 * mp.pcfd(-I_MP * nu_pc - 1, w4)],
        [mp.pcfd(-I_MP * nu_pc, w4)],
    ])
    em2 = mp.exp(-TWO_PI_MP * nu_pc)
    cols = {1: (f1, g2), 2: (f1, g1), 3: (em2 * f2, g1), 4: (f2, em2 * g1), 5: (f2, g2)}[sec]
    return mp.matrix([[cols[0][0, 0], cols[1][0, 0]], [cols[0][1, 0], cols[1][1, 0]]])


def check_e_nu0_shift_pc() -> None:
    print("[e] Checking nu=0 shift reduction to Chapter 3 Parabolic Cylinder at 45 digits...")
    for r0, s_val, label in [
        (mp.mpc("0.63", "0.41"), mp.mpc("0.7", "-0.35"), "complex s, r0"),
        (mp.mpc("-0.35", "0.72"), mp.mpc("-1.2", "0"), "real s, r0"),
        (mp.mpc("0.5", "0.25"), mp.mpc("0.7", "0.5"), "Im(s)>0 cross-cut"),
    ]:
        nu_pc = mp.log(1 + abs(r0) ** 2) / TWO_PI_MP
        kappa = I_MP * nu_pc
        b21_bar = mp.sqrt(TWO_PI_MP) * mp.exp(I_MP * PI_MP / 4) * mp.exp(PI_MP * nu_pc / 2) / (r0 * mp.gamma(I_MP * nu_pc))
        b12_bar = -mp.conj(b21_bar)
        s1 = r0
        s2 = -mp.conj(r0) / (1 + abs(r0) ** 2)
        s4 = -r0 / (1 + abs(r0) ** 2)
        s5 = mp.conj(r0)
        J1 = mp.matrix([[1, 0], [s1, 1]])
        J2 = mp.matrix([[1, s2], [0, 1]])
        J3 = mp.matrix([[mp.exp(TWO_PI_MP * I_MP * kappa), 0], [0, mp.exp(-TWO_PI_MP * I_MP * kappa)]])
        J4 = mp.matrix([[1, 0], [s4, 1]])
        J5 = mp.matrix([[1, s5], [0, 1]])

        def piv_nu0(sec: int, xi: mp.mpc, sv: mp.mpc = s_val) -> mp.matrix:
            d = mp.power(2, kappa / 2) * mp.exp(I_MP * sv * sv / 2)
            D = mp.matrix([[d, 0], [0, 1 / d]])
            pc = pc_psi_sector(sec, mp.sqrt(2) * (xi + sv), nu_pc, b12_bar, b21_bar)
            return D * SIGMA1_MP * pc * SIGMA1_MP

        # Jumps on all 5 outward rays emanating from 0
        rays = [(PI_MP / 4, 2, 1, J1), (3 * PI_MP / 4, 3, 2, J2), (PI_MP, 4, 3, J3), (-3 * PI_MP / 4, 5, 4, J4), (-PI_MP / 4, 1, 5, J5)]
        max_jump = mp.mpf(0)
        for th, sp_s, sm_s, Jk in rays:
            for r in [mp.mpf("0.5"), mp.mpf("1.4"), mp.mpf("2.7")]:
                xi = r * mp.exp(I_MP * th)
                max_jump = max(max_jump, mat_inf_norm(piv_nu0(sp_s, xi) - piv_nu0(sm_s, xi) * Jk))
        assert max_jump < mp.mpf("1e-32"), (label, max_jump)

        # Determinant & origin connection matrices C_k
        max_det = mp.mpf(0)
        sec_angles = [mp.mpf(0), PI_MP / 2, 7 * PI_MP / 8, -7 * PI_MP / 8, -PI_MP / 2]
        for sec, ang in enumerate(sec_angles, start=1):
            xi = mp.mpf("1.3") * mp.exp(I_MP * ang)
            max_det = max(max_det, abs(det2(piv_nu0(sec, xi)) - 1))
        assert max_det < mp.mpf("1e-32"), (label, max_det)

        H0_0 = piv_nu0(1, mp.mpc(0))
        err_C = max(
            mat_inf_norm(piv_nu0(2, mp.mpc(0)) - H0_0 * J1),
            mat_inf_norm(piv_nu0(3, mp.mpc(0)) - H0_0 * J1 * J2),
            mat_inf_norm(piv_nu0(5, mp.mpc(0)) - H0_0 * (J5 ** -1)),
            mat_inf_norm(piv_nu0(4, mp.mpc(0)) - H0_0 * (J5 ** -1) * (J4 ** -1)),
        )
        assert err_C < mp.mpf("1e-32"), (label, err_C)

        # Exact Psi1, Psi2 asymptotics in all 5 sectors (incl. near Sigma_3)
        d = mp.power(2, kappa / 2) * mp.exp(I_MP * s_val * s_val / 2)
        p11 = -kappa * s_val
        p12 = -I_MP * d * d * b21_bar / mp.sqrt(2)
        p21 = I_MP * b12_bar / (d * d * mp.sqrt(2))
        q11 = I_MP * kappa * (kappa + 1) / 4 + kappa * (kappa + 1) * s_val ** 2 / 2
        q22 = -I_MP * kappa * (kappa - 1) / 4 + kappa * (kappa - 1) * s_val ** 2 / 2
        q12 = (kappa - 1) * s_val * p12
        q21 = -(kappa + 1) * s_val * p21
        Psi1 = mp.matrix([[p11, p12], [p21, -p11]])
        Psi2 = mp.matrix([[q11, q12], [q21, q22]])
        assert abs(q11 + q22 - (p11 ** 2 + p12 * p21)) < mp.mpf("1e-38")

        test_angles = sec_angles + [PI_MP - mp.mpf("1e-3"), -PI_MP + mp.mpf("1e-3")]
        test_secs = [1, 2, 3, 4, 5, 3, 4]
        max_r30_err = mp.mpf(0)
        for sec, ang in zip(test_secs, test_angles):
            errs2 = []
            for r in [mp.mpf(22), mp.mpf(30)]:
                xi = r * mp.exp(I_MP * ang)
                xi_pow = mp.exp(-kappa * (mp.log(r) + I_MP * ang))
                ph = mp.exp(-I_MP * (xi * xi / 2 + s_val * xi))
                M = piv_nu0(sec, xi) * mp.matrix([[1 / (xi_pow * ph), 0], [0, xi_pow * ph]])
                errs2.append(mat_inf_norm(M - (EYE2_MP + Psi1 / xi + Psi2 / (xi * xi))))
            ratio2 = errs2[0] / errs2[1]
            max_r30_err = max(max_r30_err, errs2[1] * 30 ** 3)
            assert abs(ratio2 - (mp.mpf(30) / 22) ** 3) < mp.mpf("0.5"), (label, sec, ang, ratio2)

        # Lax pair ODEs in xi and s (with A_{-1} == 0)
        h = mp.mpf("1e-12")
        max_ode = mp.mpf(0)
        B0 = mp.matrix([[0, 2 * I_MP * p12], [-2 * I_MP * p21, 0]])
        for sec, ang in enumerate(sec_angles, start=1):
            xi = mp.mpf("1.5") * mp.exp(I_MP * ang)
            P = piv_nu0(sec, xi)
            dxi = (piv_nu0(sec, xi + h) - piv_nu0(sec, xi - h)) / (2 * h)
            ds = (piv_nu0(sec, xi, s_val + h) - piv_nu0(sec, xi, s_val - h)) / (2 * h)
            A = -I_MP * (xi + s_val) * SIGMA3_MP + B0
            B = -I_MP * xi * SIGMA3_MP + B0
            max_ode = max(max_ode, mat_inf_norm(dxi - A * P), mat_inf_norm(ds - B * P))
        assert max_ode < mp.mpf("1e-18"), (label, max_ode)

        # Schwarz symmetry for real s
        schw_str = "n/a"
        if s_val.imag == 0:
            max_schw = mp.mpf(0)
            for ang, sec, sec_c in [(mp.mpf("0.2"), 1, 1), (mp.mpf("1.1"), 2, 5), (mp.mpf("2.8"), 3, 4)]:
                xi = mp.mpf("1.6") * mp.exp(I_MP * ang)
                lhs = piv_nu0(sec, xi)
                rhs = SIGMA2_MP * mat_conj(piv_nu0(sec_c, mp.conj(xi))) * SIGMA2_MP
                max_schw = max(max_schw, mat_inf_norm(lhs - rhs))
            assert max_schw < mp.mpf("1e-32"), max_schw
            schw_str = mp.nstr(max_schw, 3)

        print(f"    [{label}] jump={mp.nstr(max_jump,3)}, det={mp.nstr(max_det,3)}, Ck={mp.nstr(err_C,3)}, ode={mp.nstr(max_ode,3)}, schw={schw_str}, max(e2*30^3)={mp.nstr(max_r30_err,4)}")


def check_f_gluing() -> None:
    print("[f] Checking v approx zeta gluing phase, UDL, jumps, E(lam), C_0, and J5*J1 > 0...")
    lam, v, zeta, s, t, th, y = sp.symbols("lam v zeta s t th y", real=True)
    t_pos = sp.Symbol("t_pos", positive=True)
    v_sub = zeta + sp.sqrt(2) * s / sp.sqrt(t_pos)
    xi_sub = sp.sqrt(2 * t_pos) * (lam + zeta / 2)
    phi_L = -v_sub * zeta / 2 + zeta ** 2 / 4
    expr_zero(t_pos * (v_sub * lam + lam ** 2) - (t_pos * phi_L + xi_sub ** 2 / 2 + s * xi_sub), " gluing phase identity")

    G = sp.Matrix([[sp.cos(th), sp.sin(th)], [-sp.sin(th), sp.cos(th)]])
    DL = sp.sqrt(1 + y ** 2) + sp.cos(2 * th) * y
    DR = sp.sqrt(1 + y ** 2) - sp.cos(2 * th) * y
    m = sp.sin(2 * th) * y
    B_mat = sp.Matrix([[DL, m], [m, DR]])
    B_from_G = G.inv() * sp.diag(sp.sqrt(1 + y ** 2) + y, sp.sqrt(1 + y ** 2) - y) * G
    mat_zero((B_from_G - B_mat).applyfunc(sp.trigsimp), " B = G^-1 e^{-2pi mu/zeta s3} G")
    UR = sp.Matrix([[1, m / DR], [0, 1]])
    LR = sp.Matrix([[1, 0], [m / DR, 1]])
    mat_zero((UR * sp.diag(1 / DR, DR) * LR - B_mat).applyfunc(sp.trigsimp), " B = UDL")

    # D_cut jump cancellations
    Dp = sp.diag(sp.sqrt(DR), 1 / sp.sqrt(DR))
    Dm = sp.diag(1 / sp.sqrt(DR), sp.sqrt(DR))
    J1 = sp.Matrix([[1, 0], [m, 1]])
    J3 = sp.diag(1 / DR, DR)
    J5 = sp.Matrix([[1, m], [0, 1]])
    mat_zero(Dm * Dp.inv() - sp.diag(1 / DR, DR), " jump on (-zeta/2, -zeta/2+r)")
    mat_zero(Dp * J3 * Dm.inv() - ID2_SP, " no jump on (-zeta/2-r, -zeta/2)")
    mat_zero(Dp * J1 * Dp.inv() - LR, " jump on Sigma_1")
    mat_zero(Dm * J5 * Dm.inv() - UR, " jump on Sigma_5")

    # 45-digit check of E(lam), Delta(lam)^(-s3), C_0, Schwarz, and J5*J1 > 0
    th_n = mp.mpf("0.4")
    mu_n = mp.mpf("0.5")
    zeta_n = mp.mpf("0.8")
    s_n = mp.mpf("0.3")
    y_n = mp.sinh(-TWO_PI_MP * mu_n / zeta_n)
    m_n = mp.sin(2 * th_n) * y_n
    DR_n = mp.sqrt(1 + y_n ** 2) - mp.cos(2 * th_n) * y_n
    kappa_n = I_MP * mp.log(DR_n) / TWO_PI_MP
    nu_n = -I_MP * mu_n / zeta_n

    G_n = mp.matrix([[mp.cos(th_n), mp.sin(th_n)], [-mp.sin(th_n), mp.cos(th_n)]])
    LR_n = mp.matrix([[1, 0], [m_n / DR_n, 1]])
    DR_half = mp.matrix([[mp.sqrt(DR_n), 0], [0, 1 / mp.sqrt(DR_n)]])
    J1_n = mp.matrix([[1, 0], [m_n, 1]])
    J3_n = mp.matrix([[1 / DR_n, 0], [0, DR_n]])
    J5_n = mp.matrix([[1, m_n], [0, 1]])
    C0_n = G_n * (LR_n ** -1) * DR_half
    e2nu = mp.matrix([[mp.exp(TWO_PI_MP * I_MP * nu_n), 0], [0, mp.exp(-TWO_PI_MP * I_MP * nu_n)]])
    err_C0 = mat_inf_norm((C0_n ** -1) * e2nu * C0_n - (J5_n ** -1) * (J3_n ** -1) * (J1_n ** -1))
    err_C0_schw = mat_inf_norm(
        SIGMA2_MP * mat_conj(C0_n) * SIGMA2_MP
        - mp.matrix([[mp.exp(-TWO_PI_MP * mu_n / zeta_n), 0], [0, mp.exp(TWO_PI_MP * mu_n / zeta_n)]]) * C0_n
    )
    C2_n = C0_n * J1_n
    Cm2_n = C0_n * (J5_n ** -1)
    em2nu = mp.matrix([[mp.exp(-TWO_PI_MP * I_MP * nu_n), 0], [0, mp.exp(TWO_PI_MP * I_MP * nu_n)]])
    err_S3_C = mat_inf_norm(C2_n * J3_n - em2nu * Cm2_n)
    assert max(abs(det2(C0_n) - 1), err_C0, err_C0_schw, err_S3_C) < mp.mpf("1e-38")

    # E(lam) * xi^(-kappa*s3) * exp(I*t*phi_L*s3) * D_cut^(-1) == Delta(lam)^(-s3)
    max_E_id = mp.mpf(0)
    max_E_norm = mp.mpf(0)
    for t_n in [mp.mpf(100), mp.mpf(10000), mp.mpf(1000000)]:
        v_n = zeta_n + mp.sqrt(2) * s_n / mp.sqrt(t_n)
        phi_L_n = -v_n * zeta_n / 2 + zeta_n ** 2 / 4
        for k in range(8):
            ang = mp.mpf("0.2") + k * PI_MP / 4
            lam_n = -zeta_n / 2 + mp.mpf("0.05") * mp.exp(I_MP * ang)
            xi_n = mp.sqrt(2 * t_n) * (lam_n + zeta_n / 2)
            D_cut = DR_half if lam_n.imag > 0 else (DR_half ** -1)
            E_11 = mp.exp(kappa_n * mp.log(zeta_n / 2 - lam_n)) * mp.exp(kappa_n * mp.log(2 * t_n) / 2) * mp.exp(-I_MP * t_n * phi_L_n)
            E_n = mp.matrix([[E_11, 0], [0, 1 / E_11]])
            max_E_norm = max(max_E_norm, mat_inf_norm(E_n), mat_inf_norm(E_n ** -1))
            xi_m = mp.matrix([[mp.exp(-kappa_n * mp.log(xi_n)), 0], [0, mp.exp(kappa_n * mp.log(xi_n))]])
            ph_L_m = mp.matrix([[mp.exp(I_MP * t_n * phi_L_n), 0], [0, mp.exp(-I_MP * t_n * phi_L_n)]])
            del_inv_11 = mp.exp(kappa_n * mp.log((lam_n - zeta_n / 2) / (lam_n + zeta_n / 2)))
            del_inv = mp.matrix([[del_inv_11, 0], [0, 1 / del_inv_11]])
            max_E_id = max(max_E_id, mat_inf_norm(E_n * xi_m * ph_L_m * (D_cut ** -1) - del_inv))
    assert max_E_id < mp.mpf("1e-38"), max_E_id

    # Positive definiteness of J5*J1 for real m
    for m_t in [mp.mpf("-10"), mp.mpf("-0.5"), mp.mpf("0"), mp.mpf("2.3")]:
        P_pos = mp.matrix([[1 + m_t * m_t, m_t], [m_t, 1]])
        assert P_pos[0, 0] > 0 and det2(P_pos) == 1
    print(f"    PASSED (C0={mp.nstr(err_C0,3)}, S3={mp.nstr(err_S3_C,3)}, E_id={mp.nstr(max_E_id,3)}, max||E,E^-1||={mp.nstr(max_E_norm,4)}).")


def main() -> None:
    check_a_monodromy()
    check_b_lax_from_asymptotics()
    check_c_zero_curvature_and_piv()
    check_d_special_solutions()
    check_e_nu0_shift_pc()
    check_f_gluing()
    print("ALL CHECKS PASSED: Chapter 13 Painleve IV Local Parametrix")


if __name__ == "__main__":
    main()
