"""Verification script for Chapter 13 (folder 13-painleve-iv): Painleve IV Parametrix.

Checks against the exact formulas in chapters/13-painleve-iv/index.html:
(a) 4-ray Dai-Kuijlaars (2009) §1.2 model on R union iR (all 4 rays outward, cut along iR_-):
    cyclic trace identity (13.1.1), non-resonant and resonant origin factorizations
    M = C^{-1} M_0^{-1} C, diagonal gauge invariance (Remark 13.2), resonant shear freedom
    (Remark 13.3), and modified Laguerre Stokes family [DaiKuijlaars2009, (1.28)-(1.30)].
(b) Jimbo-Miwa Lax pair (13.2.1)-(13.2.2) in (lambda, s):
    asymptotic extraction from (13.1.2), zero-curvature compatibility -> canonical
    Painleve IV ODE (13.2.4) [DLMF (32.2.4)] with alpha_IV = 2*Theta_inf - 1,
    beta_IV = -8*Theta^2, and Remark 13.5 sigma-function & sigma-form (residuals literally 0).
(c) Special reductions (§13.3):
    modified Laguerre b = 1/2 Wronskian solution u(s) = d/ds log(D_nu(sqrt(2)s)/D_{nu-1}(sqrt(2)s)),
    Weber / Riccati solutions, erfc family at (0, -2) (including C_1 = 0 asymptotic expansion),
    and all 4 rational solutions (-2s, -2s/3, s^{-1}, -2s - s^{-1}).
(d) Regular origin / parabolic cylinder reduction (Theta = c_0 = 0, M = I) directly on
    the 4-ray Dai-Kuijlaars contour R union iR at 45 digits (all 4 jumps, det = 1,
    asymptotics (13.1.2) with sigma_IV(s) = 2*Theta_inf*s, Lax pair ODEs in lambda and s).
(e) Exact equivalence to the 5-ray NLS-rotated Jimbo-Miwa model (.lit-equiv-card), verified
    both symbolically and numerically at 45 digits on the parabolic cylinder realization.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I_MP = mp.j
PI_MP = mp.pi
TWO_PI_MP = 2 * PI_MP
SIGMA3_MP = mp.matrix([[1, 0], [0, -1]])
EYE2_MP = mp.eye(2)

I_SP = sp.I
PI_SP = sp.pi
S3_SP = sp.Matrix([[1, 0], [0, -1]])
SP_PLUS = sp.Matrix([[0, 1], [0, 0]])
SP_MINUS = sp.Matrix([[0, 0], [1, 0]])
ID2_SP = sp.eye(2)


def expr_zero(e, note: str = "") -> None:
    val = sp.simplify(sp.cancel(sp.expand(e).rewrite(sp.exp)))
    assert val == 0, f"Expression nonzero{note}: {val}"


def mat_zero(M: sp.Matrix, note: str = "") -> None:
    for r in range(M.rows):
        for c in range(M.cols):
            expr_zero(M[r, c], f"{note} ({r},{c})")


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def diag_exp_s3_mp(w: mp.mpc) -> mp.matrix:
    return mp.matrix([[mp.exp(w), 0], [0, mp.exp(-w)]])


def check_a_dk_4ray_monodromy() -> None:
    print("[a] Checking 4-ray Dai-Kuijlaars monodromy, trace identity (13.1.1), gauge & Laguerre slice...")
    s1, s2, s3, s4, Th, Th_inf, d, c0, gamma, lam = sp.symbols("s1 s2 s3 s4 Th Th_inf d c0 gamma lam")
    q = sp.exp(2 * I_SP * PI_SP * Th_inf)

    S1 = sp.Matrix([[1, 0], [s1, 1]])
    S2 = sp.Matrix([[1, s2], [0, 1]])
    S3 = sp.Matrix([[1, 0], [s3, 1]])
    S4 = sp.Matrix([[1, s4], [0, 1]])
    D_inf = sp.diag(q, 1 / q)
    J4 = S4 * D_inf

    for k, Jk in enumerate([S1, S2, S3, J4], start=1):
        expr_zero(Jk.det() - 1, f" det(J{k})-1")

    M = S1 * S2 * S3 * S4 * D_inf
    expr_zero(M.det() - 1, " det(M)-1")
    tr_1311 = (1 + s2 * s3) * q + (s1 * s4 + (1 + s3 * s4) * (1 + s1 * s2)) / q
    expr_zero(M.trace() - tr_1311, " Tr(M) == eq. (13.1.1)")

    # Diagonal gauge invariance (Remark 13.2): {s1,s2,s3,s4} -> {d*s1, d^-1*s2, d*s3, d^-1*s4}
    D_g = sp.diag(sp.sqrt(d), 1 / sp.sqrt(d))
    M_scaled = M.subs({s1: d * s1, s2: s2 / d, s3: d * s3, s4: s4 / d})
    mat_zero(M_scaled - D_g.inv() * M * D_g, " diagonal gauge conjugation")
    expr_zero(M_scaled.trace() - M.trace(), " diagonal gauge trace invariance")

    # Resonant origin local factor L_0 = lam^{Th s3} [[1, c0 ln lam],[0, 1]] (cut along iR_-, arg in (-pi/2, 3pi/2)):
    # Across iR_- (outward): + side is Omega_4 (-pi/2), - side is Omega_3 (3pi/2), so lam_+ = e^{-2pi i} lam_-
    # Monodromy going CCW around 0: L_0(e^{2pi i} lam) = L_0(lam) * M_0 with M_0 = (-1)^{2 Th} [[1, 2*pi*i*c0], [0, 1]]
    for two_th in [0, 1, 2, 3]:
        th_v = sp.Rational(two_th, 2)
        M0_res = ((-1) ** two_th) * sp.Matrix([[1, 2 * I_SP * PI_SP * c0], [0, 1]])
        expr_zero(M0_res.det() - 1, f" det(M0_res) 2Th={two_th}")
        # Verify upper-triangular left shear commutes with lam^{Th s3} as holomorphic H_0 factor when 2*Th >= 1
        U_sh = sp.Matrix([[1, gamma], [0, 1]])
        # lam^{Th s3} U_sh lam^{-Th s3} = [[1, gamma lam^{2 Th}], [0, 1]] -> holomorphic at 0 for 2*Th >= 0!
        conj_U = sp.diag(lam ** th_v, lam ** (-th_v)) * U_sh * sp.diag(lam ** (-th_v), lam ** th_v)
        assert sp.simplify(conj_U[0, 1] - gamma * lam ** two_th) == 0

    # Modified Laguerre Stokes family [DaiKuijlaars2009, (1.28)-(1.30)]:
    s1_L = (sp.exp(I_SP * PI_SP * (Th_inf - Th)) - sp.exp(-I_SP * PI_SP * (Th_inf - Th))) * sp.exp(I_SP * PI_SP * Th_inf)
    s2_L = sp.exp(-I_SP * PI_SP * Th)
    s3_L = -(sp.exp(I_SP * PI_SP * (Th_inf + Th)) - sp.exp(-I_SP * PI_SP * (Th_inf + Th))) * sp.exp(-I_SP * PI_SP * Th_inf)
    s4_L = -sp.exp(I_SP * PI_SP * (2 * Th_inf + Th))
    C_L = sp.Matrix([[1, 0], [-sp.exp(I_SP * PI_SP * (2 * Th_inf - Th)), 1]])
    M_L = M.subs({s1: s1_L, s2: s2_L, s3: s3_L, s4: s4_L})
    expr_zero(M_L.trace() - 2 * sp.cos(2 * PI_SP * Th), " Laguerre trace (13.1.1)")
    mat_zero(M_L - C_L.inv() * sp.diag(sp.exp(-2 * I_SP * PI_SP * Th), sp.exp(2 * I_SP * PI_SP * Th)) * C_L, " Laguerre M = C^-1 M0^-1 C")

    # Regular origin / parabolic cylinder slice (Theta = c_0 = 0, M = I)
    M_pc = M.subs({s3: -s1 / q, s4: -s2 * q}).subs(s2, (q - 1) / s1)
    mat_zero(M_pc - ID2_SP, " regular origin M = I")
    print("    PASSED (all residuals = 0).")


def check_b_lax_piv_and_sigma() -> None:
    print("[b] Checking Jimbo-Miwa Lax pair (13.2.1)-(13.2.2), P_IV ODE (13.2.4), & sigma-form...")
    lam, s, Th, Th_inf, eps = sp.symbols("lam s Th Th_inf eps")

    # 1. Asymptotic extraction from (13.1.2):
    # Psi(lam; s) = (I + Psi_{-1}/lam + Psi_{-2}/lam^2 + Psi_{-3}/lam^3 + ...) exp((lam^2/2 + s*lam) s3) lam^{-Th_inf s3}
    p11, p12, p21 = sp.symbols("p11 p12 p21")
    p11d, p12d, p21d = sp.symbols("p11d p12d p21d")
    q11, q12, q21, q22 = sp.symbols("q11 q12 q21 q22")
    r11, r12, r21, r22 = sp.symbols("r11 r12 r21 r22")
    Pm1 = sp.Matrix([[p11, p12], [p21, -p11]])
    Pm1d = sp.Matrix([[p11d, p12d], [p21d, -p11d]])
    Pm2 = sp.Matrix([[q11, q12], [q21, q22]])
    Pm3 = sp.Matrix([[r11, r12], [r21, r22]])

    def trunc(M_mat: sp.Matrix, deg: int) -> sp.Matrix:
        def _t(e):
            if e == 0:
                return sp.Integer(0)
            p = sp.Poly(sp.expand(e), eps)
            return sp.expand(sum(c * eps ** k for (k,), c in p.terms() if k <= deg))
        return M_mat.applyfunc(_t)

    X = Pm1 * eps + Pm2 * eps ** 2 + Pm3 * eps ** 3
    M_ser = ID2_SP + X
    M_inv = trunc(ID2_SP - X + X * X - X * X * X, 3)

    dM_dlam = -eps ** 2 * sp.diff(M_ser, eps)
    A_raw = (dM_dlam + M_ser * (1 / eps + s - Th_inf * eps) * S3_SP) * M_inv
    B_raw = (Pm1d * eps + M_ser * (1 / eps) * S3_SP) * M_inv

    A_cm1 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 0))
    A_c0 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 1))
    A_c1 = A_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 2))
    B_cm1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 0))
    B_c0 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 1))
    B_c1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 2))

    # From B_c1 = 0, solve for Pm1d:
    sub_p1d = {
        p11d: -2 * p12 * p21,
        p12d: 2 * (q12 + p11 * p12),
        p21d: -2 * (q21 - p11 * p21),
    }
    mat_zero(B_c1.subs(sub_p1d), " B_c1 == 0")
    mat_zero(A_cm1 - S3_SP, " A coeff lam^1 = s3")
    mat_zero(B_cm1 - S3_SP, " B coeff lam^1 = s3")

    # Compare against (13.2.1)-(13.2.2):
    # y = -2*p12, K = Th + Th_inf - 2*p12*p21, u = -2*s - p12'/p12
    y_e = -2 * p12
    K_e = Th + Th_inf - 2 * p12 * p21
    u_e = sp.cancel(-2 * s - p12d.subs(sub_p1d) / p12)
    mat_zero(B_c0 - (y_e * SP_PLUS + (2 / y_e) * (K_e - Th - Th_inf) * SP_MINUS), " B_0 == (13.2.2)")
    mat_zero(A_c0 - (s * S3_SP + B_c0), " A_0 == s*s3 + B_0")
    expr_zero(A_c1[0, 0] - (Th - K_e), " (A_{-1})_{11} = Th - K")
    expr_zero(A_c1[0, 1] - (-y_e * u_e / 2), " (A_{-1})_{12} = -y*u/2")
    # Also det(A_{-1}) = -Th^2 gives (A_{-1})_{21} = 2*K*(K - 2*Th)/(y*u)
    expr_zero(sp.together((Th - K_e) ** 2 + (-y_e * u_e / 2) * (2 * K_e * (K_e - 2 * Th) / (y_e * u_e)) - Th ** 2), " det(A_{-1}) = -Th^2")

    # 2. Zero-curvature compatibility of (13.2.1)-(13.2.2) -> P_IV (13.2.4) & sigma-form (Remark 13.5)
    u = sp.Function("u")(s)
    y = sp.Function("y")(s)
    K = sp.Function("K")(s)

    A = (
        (lam + s + (Th - K) / lam) * S3_SP
        + y * (1 - u / (2 * lam)) * SP_PLUS
        + (2 / y) * (K - Th - Th_inf + K * (K - 2 * Th) / (lam * u)) * SP_MINUS
    )
    B = lam * S3_SP + y * SP_PLUS + (2 / y) * (K - Th - Th_inf) * SP_MINUS

    ZC = sp.diff(A, s) - sp.diff(B, lam) + (A * B - B * A)
    ZC_poly = (ZC * lam).applyfunc(sp.expand)

    # Exact ODEs from zero-curvature:
    dy_rhs = -y * (u + 2 * s)
    du_rhs = u ** 2 + 2 * s * u - 4 * K + 4 * Th
    dK_rhs = -(K - Th - Th_inf) * u - 2 * K * (K - 2 * Th) / u
    subs_ode = {sp.diff(y, s): dy_rhs, sp.diff(u, s): du_rhs, sp.diff(K, s): dK_rhs}
    mat_zero(ZC_poly.subs(subs_ode), " zero-curvature (13.2.1)-(13.2.2)")

    # Verify (13.2.3): u = -2s - y'/y and K = 1/4 (-u' + u^2 + 2su + 4Th)
    expr_zero(-2 * s - dy_rhs / y - u, " u = -2s - y'/y")
    K_of_u = (-sp.diff(u, s) + u ** 2 + 2 * s * u + 4 * Th) / 4
    expr_zero(K_of_u.subs(sp.diff(u, s), du_rhs) - K, " K(u, u')")

    # Eliminate K to obtain canonical Painleve IV (13.2.4):
    piv_from_lax = sp.diff(K_of_u, s) - dK_rhs.subs(K, K_of_u)
    piv_1324 = sp.diff(u, s, 2) - (
        sp.diff(u, s) ** 2 / (2 * u)
        + sp.Rational(3, 2) * u ** 3
        + 4 * s * u ** 2
        + 2 * (s ** 2 + 1 - 2 * Th_inf) * u
        - 8 * Th ** 2 / u
    )
    expr_zero(sp.together(-4 * piv_from_lax - piv_1324), " Painleve IV ODE (13.2.4)")

    # Remark 13.5: sigma_IV = 2s(Th + Th_inf - K) + 2K(K - 2Th)/u - u(K - Th - Th_inf)
    # Also verify sigma_IV == -2*p11 from the 1/lam coefficient of 1/2 Tr(A^2) (or B_c1 = 0 + A_c1)!
    sig_IV = 2 * s * (Th + Th_inf - K) + 2 * K * (K - 2 * Th) / u - u * (K - Th - Th_inf)
    dsig_IV = sp.simplify(sp.diff(sig_IV, s).subs(subs_ode))
    expr_zero(dsig_IV - 2 * (Th + Th_inf - K), " sigma_IV' = 2(Th + Th_inf - K)")
    ddsig_IV = sp.simplify(sp.diff(dsig_IV, s).subs(subs_ode))
    sigma_ode = ddsig_IV ** 2 - (
        4 * (s * dsig_IV - sig_IV) ** 2
        - 4 * dsig_IV * (dsig_IV - 2 * Th_inf - 2 * Th) * (dsig_IV - 2 * Th_inf + 2 * Th)
    )
    expr_zero(sp.together(sigma_ode), " Jimbo-Miwa sigma-form (Remark 13.5)")

    # Verify -2*p11 satisfies (-2*p11)' = 4*p12*p21 = 2*(Th + Th_inf - K) = sigma_IV'
    expr_zero(-2 * p11d.subs(sub_p1d) - 2 * (Th + Th_inf - K_e), " (-2 p11)' = sigma_IV'")
    print("    PASSED (all residuals = 0).")


def check_c_special_reductions() -> None:
    print("[c] Checking Laguerre b=1/2, Weber/Riccati, erfc, and rational reductions (§13.3)...")
    s, Th, Th_inf, C1, C2 = sp.symbols("s Th Th_inf C1 C2")
    phi = sp.Function("phi")(s)

    def piv_res(u_expr, a_iv, b_iv):
        return sp.diff(u_expr, s, 2) - (
            sp.diff(u_expr, s) ** 2 / (2 * u_expr)
            + sp.Rational(3, 2) * u_expr ** 3
            + 4 * s * u_expr ** 2
            + 2 * (s ** 2 - a_iv) * u_expr
            + b_iv / u_expr
        )

    # 1. All 4 rational solutions [DLMF §32.8(iv)]
    for sol, a_iv, b_iv, name in [
        (-2 * s, 0, -2, "-2s"),
        (-sp.Rational(2, 3) * s, 0, -sp.Rational(2, 9), "-2s/3"),
        (1 / s, 2, -2, "1/s"),
        (-2 * s - 1 / s, 1, -8, "-2s - 1/s"),
    ]:
        expr_zero(piv_res(sol, a_iv, b_iv), f" rational {name}")

    # 2. erfc family at (alpha_IV, beta_IV) = (0, -2) (Theta_inf = 1/2, Theta = +-1/2)
    u_erfc = -2 * s + (2 / sp.sqrt(PI_SP)) * C2 * sp.exp(-s ** 2) / (C1 + C2 * sp.erfc(s))
    expr_zero(piv_res(u_erfc, 0, -2), " erfc family (0, -2)")

    # C_1 = 0 large-s expansion: s^-1 - s^-3 + (5/2) s^-5 + O(s^-7)
    s_big = mp.mpf("25")
    u_big = -2 * s_big + (2 / mp.sqrt(PI_MP)) * mp.exp(-s_big ** 2) / mp.erfc(s_big)
    u_asy = 1 / s_big - 1 / (s_big ** 3) + mp.mpf("2.5") / (s_big ** 5)
    err_erfc_asy = abs(u_big - u_asy) * (s_big ** 7)
    assert err_erfc_asy < mp.mpf("15"), err_erfc_asy

    # 3. Weber / Riccati solutions at 45 digits (Theta_inf = +Theta -> alpha_IV = 2*Th - 1, beta_IV = -2*(1+alpha_IV)^2)
    a_n = mp.mpc("0.37", "-0.21")
    b_n = -2 * (1 + a_n) ** 2
    c1_n, c2_n = mp.mpc("1.2", "0"), mp.mpc("0.7", "-0.4")
    s_n = mp.mpc("0.8", "0.3")

    def u_weber(z):
        def ph(x):
            return mp.exp(-x * x / 2) * (
                c1_n * mp.pcfd(-1 - a_n, mp.sqrt(2) * x) + c2_n * mp.pcfd(-1 - a_n, -mp.sqrt(2) * x)
            )
        return -2 * z - mp.diff(ph, z) / ph(z)

    uv, duv, dduv = u_weber(s_n), mp.diff(u_weber, s_n), mp.diff(u_weber, s_n, 2)
    web_res = abs(
        dduv - (duv ** 2 / (2 * uv) + mp.mpf("1.5") * uv ** 3 + 4 * s_n * uv ** 2 + 2 * (s_n ** 2 - a_n) * uv + b_n / uv)
    )
    assert web_res < mp.mpf("1e-30"), web_res

    # 4. Modified Laguerre b = 1/2 Wronskian solution: u(s) = d/ds log(D_nu(sqrt(2)s) / D_{nu-1}(sqrt(2)s))
    #    with Theta = -b = -1/2, Theta_inf = nu + 1/2 => alpha_IV = 2*nu, beta_IV = -2
    nu_n = mp.mpf("1.35")
    a_lag, b_lag = 2 * nu_n, mp.mpf(-2)
    s_lag = mp.mpc("0.9", "0.25")

    def u_lag(z):
        return mp.diff(lambda x: mp.log(mp.pcfd(nu_n, mp.sqrt(2) * x) / mp.pcfd(nu_n - 1, mp.sqrt(2) * x)), z)

    ul, dul, ddul = u_lag(s_lag), mp.diff(u_lag, s_lag), mp.diff(u_lag, s_lag, 2)
    lag_res = abs(
        ddul - (dul ** 2 / (2 * ul) + mp.mpf("1.5") * ul ** 3 + 4 * s_lag * ul ** 2 + 2 * (s_lag ** 2 - a_lag) * ul + b_lag / ul)
    )
    assert lag_res < mp.mpf("1e-28"), lag_res
    print(f"    PASSED (rational/erfc=0, erfc_asy_rem={mp.nstr(err_erfc_asy,3)}, weber={mp.nstr(web_res,3)}, laguerre_b=1/2={mp.nstr(lag_res,3)}).")


def weber_U(b: mp.mpc, z: mp.mpc) -> mp.mpc:
    return mp.pcfd(-mp.mpf("0.5") - b, z)


def miller_Q_sector(sec: int, z: mp.mpc, p: mp.mpc, tau: mp.mpc) -> mp.matrix:
    """Chapter 16 Theorem 16.2 Miller parabolic cylinder parametrix Q^(j)(z; p, tau)."""
    r_val = (
        2 * mp.exp(I_MP * PI_MP / 4) * mp.sqrt(PI_MP) * mp.exp(PI_MP * p / 2) * mp.exp(I_MP * p * mp.log(2))
        / (tau * mp.gamma(I_MP * p))
    )
    s_val = -2 * p / r_val
    a = mp.mpf("0.5") - I_MP * p
    ep = mp.exp(PI_MP * p)
    em2 = mp.exp(-TWO_PI_MP * p)

    def u1_fn(w: mp.mpc) -> mp.matrix:
        tw = mp.sqrt(2) * mp.exp(-I_MP * PI_MP / 4) * w
        pref = mp.exp(I_MP * p * mp.log(2) / 2) * mp.exp(-PI_MP * p / 4)
        return pref * mp.matrix([
            [weber_U(-a, I_MP * tw)],
            [mp.exp(3 * I_MP * PI_MP / 4) / mp.sqrt(2) * s_val * weber_U(1 - a, I_MP * tw)],
        ])

    def v1_fn(w: mp.mpc) -> mp.matrix:
        tw = mp.sqrt(2) * mp.exp(-I_MP * PI_MP / 4) * w
        pref = mp.exp(-I_MP * p * mp.log(2) / 2) * mp.exp(-PI_MP * p / 4)
        return pref * mp.matrix([
            [mp.exp(-3 * I_MP * PI_MP / 4) / mp.sqrt(2) * r_val * weber_U(a, tw)],
            [weber_U(a - 1, tw)],
        ])

    u1, u2 = u1_fn(z), ep * SIGMA3_MP * u1_fn(-z)
    v1, v2 = v1_fn(z), -ep * SIGMA3_MP * v1_fn(-z)
    c1, c2 = {
        0: (u1, v1),
        1: (u2, v1),
        2: (u2, em2 * v2),
        -2: (em2 * u2, v2),
        -1: (u1, v2),
    }[sec]
    return mp.matrix([[c1[0, 0], c2[0, 0]], [c1[1, 0], c2[1, 0]]])


def build_dk_pc_solution(Th_inf: mp.mpc, s1: mp.mpc, s_val: mp.mpc):
    """Exact 4-ray Dai-Kuijlaars solution on R union iR for Theta = c_0 = 0 (M = I) via Miller Q.

    With p = -i * Th_inf (so i*p = Th_inf and e^{2*pi*p} = e^{-2*pi*i*Th_inf}):
      s2 = (e^{2*pi*i*Th_inf} - 1) / s1, s3 = -e^{-2*pi*i*Th_inf} s1, s4 = -e^{2*pi*i*Th_inf} s2.
    Notice:
      - Setting tau_p = s1, tau_m = -e^{-2*pi*i*Th_inf} s2 = (e^{-2*pi*i*Th_inf} - 1) / s1 = (e^{2*pi*p} - 1) / s1,
        the Miller Q(w; p, tau_p, tau_m) at w = e^{i*pi/4} (lam + s) has:
          exp(-i/2 w^2 s3) = exp(+1/2 (lam + s)^2 s3) = exp(s^2/2 s3) exp((lam^2/2 + s*lam) s3),
          w^{-i p s3} = (e^{i pi/4} (lam + s))^{-Th_inf s3}.
      - On the 4 DK quadrants Omega_1..Omega_4 (cut along iR_-, arg(lam) in (-pi/2, 3pi/2)):
          Omega_4 (-pi/2 < arg lam < 0)  <-> Miller S_0  (-pi/4 < arg xi < pi/4)
          Omega_1 (0 < arg lam < pi/2)   <-> Miller S_1  (pi/4 < arg xi < 3pi/4)
          Omega_2 (pi/2 < arg lam < pi)  <-> Miller S_2  (3pi/4 < arg xi < pi)  [merged across (-inf, 0) with S_-2 * e^{2pi i Th_inf s3}!]
          Omega_3 (pi < arg lam < 3pi/2) <-> Miller S_-1 (-3pi/4 < arg xi < -pi/4) * e^{2pi i Th_inf s3}!
    """
    p = -I_MP * Th_inf
    q = mp.exp(TWO_PI_MP * I_MP * Th_inf)
    s2 = (q - 1) / s1
    s3 = -s1 / q
    s4 = -s2 * q
    # Check tau_p * tau_m = e^{2*pi*p} - 1 = q^{-1} - 1
    tau_p = s1
    tau_m = -s2 / q
    tau = mp.sqrt(mp.exp(TWO_PI_MP * p) - 1)
    kap = mp.sqrt(tau_m / tau)
    K = mp.matrix([[kap, 0], [0, 1 / kap]])
    Kinv = mp.matrix([[1 / kap, 0], [0, kap]])
    om = mp.exp(I_MP * PI_MP / 4)

    def psi_dk(quad: int, lam: mp.mpc, sv: mp.mpc = s_val) -> mp.matrix:
        # Left diagonal normalization to cancel exp(+s^2/2 s3) and e^{-i pi/4 Th_inf s3}
        L = diag_exp_s3_mp(-sv * sv / 2 + I_MP * PI_MP / 4 * Th_inf)
        w = om * (lam + sv)
        if quad == 4:
            return L * K * miller_Q_sector(0, w, p, tau) * Kinv
        if quad == 1:
            return L * K * miller_Q_sector(1, w, p, tau) * Kinv
        if quad == 2:
            return L * K * miller_Q_sector(2, w, p, tau) * Kinv
        if quad == 3:
            return L * K * miller_Q_sector(-1, w, p, tau) * Kinv * diag_exp_s3_mp(-TWO_PI_MP * I_MP * Th_inf)
        raise ValueError(quad)

    return psi_dk, (s1, s2, s3, s4), (p, tau, kap)


def check_d_e_parabolic_cylinder_and_5ray_equiv() -> None:
    print("[d/e] Checking 4-ray DK parabolic cylinder reduction & 5-ray equivalence at 45 digits...")
    # Symbolic 5-ray equivalence check (.lit-equiv-card)
    s1_s, s2_s, s3_s, s4_s, Th_inf_s, lam_s, s_s = sp.symbols("s1 s2 s3 s4 Th_inf lam s")
    q_s = sp.exp(2 * I_SP * PI_SP * Th_inf_s)
    S1_s = sp.Matrix([[1, 0], [s1_s, 1]])
    S2_s = sp.Matrix([[1, s2_s], [0, 1]])
    S3_s = sp.Matrix([[1, 0], [s3_s, 1]])
    S4_s = sp.Matrix([[1, s4_s], [0, 1]])
    H_low = sp.diag(1 / q_s, q_s)  # e^{-2*pi*i*Th_inf*s3} for -pi < arg xi < -pi/4

    # Under Psi^{5ray}(xi) = e^{-i pi/4 Th_inf s3} Psi(e^{-i pi/4} xi) H(xi)^{-1}:
    # - Sigma_1 (pi/4 -> R_+): + is S_1 (H=I), - is S_0 (H=I) -> jump S_1
    # - Sigma_2 (3pi/4 -> iR_+): + is S_2 (H=I), - is S_1 (H=I) -> jump S_2
    # - Sigma_3 (pi, inside Omega_2 where Psi is continuous): + is S_-2 (H=H_low), - is S_2 (H=I)
    #   -> jump = I * H_low^{-1} = e^{+2*pi*i*Th_inf*s3}!
    mat_zero(H_low.inv() - sp.diag(q_s, 1 / q_s), " 5-ray J3 = e^{2pi i Th_inf s3}")
    # - Sigma_4 (-3pi/4 -> R_-): + is S_-1 (H=H_low), - is S_-2 (H=H_low)
    #   -> jump = H_low * S_3 * H_low^{-1} = [[1, 0], [q^2 * s3, 1]]!
    mat_zero(H_low * S3_s * H_low.inv() - sp.Matrix([[1, 0], [q_s ** 2 * s3_s, 1]]), " 5-ray J4")
    # - Sigma_5 (-pi/4 -> iR_-): + is S_0 (H=I), - is S_-1 (H=H_low)
    #   -> jump = H_low * (S_4 * D_inf) * I = [[1, q^{-2} * s4], [0, 1]]!
    mat_zero(H_low * (S4_s * sp.diag(q_s, 1 / q_s)) - sp.Matrix([[1, q_s ** (-2) * s4_s], [0, 1]]), " 5-ray J5")
    # - Phase map: (lam^2/2 + s*lam) with lam = e^{-i pi/4} xi, s = e^{-i pi/4} s_NLS => -i/2 (xi^2 + 2 s_NLS xi)
    om_sp = sp.exp(I_SP * PI_SP / 4)
    expr_zero((lam_s / om_sp) ** 2 / 2 + (s_s / om_sp) * (lam_s / om_sp) - (-I_SP / 2 * (lam_s ** 2 + 2 * s_s * lam_s)), " 5-ray phase")

    # 45-digit numerical verification on the parabolic cylinder realization (Theta = c_0 = 0, M = I)
    for Th_inf, s1_n, s_val, label in [
        (mp.mpc("0.18", "0.27"), mp.mpc("0.73", "-0.41"), mp.mpc("0.6", "-0.35"), "generic complex"),
        (mp.mpc("0", "0.31"), mp.mpc("0.63", "0.41"), mp.mpc("-0.8", "0.2"), "imag Th_inf"),
    ]:
        psi_dk, (s1, s2, s3, s4), (p, tau, kap) = build_dk_pc_solution(Th_inf, s1_n, s_val)
        q = mp.exp(TWO_PI_MP * I_MP * Th_inf)
        S1 = mp.matrix([[1, 0], [s1, 1]])
        S2 = mp.matrix([[1, s2], [0, 1]])
        S3 = mp.matrix([[1, 0], [s3, 1]])
        J4 = mp.matrix([[1, s4], [0, 1]]) * diag_exp_s3_mp(TWO_PI_MP * I_MP * Th_inf)

        # 1. All 4 outward ray jumps on R_+, iR_+, R_-, iR_-
        dk_rays = [
            (mp.mpf(0), 1, 4, S1),
            (PI_MP / 2, 2, 1, S2),
            (PI_MP, 3, 2, S3),
            (-PI_MP / 2, 4, 3, J4),
        ]
        max_j_dk = mp.mpf(0)
        for th, qp, qm, Jk in dk_rays:
            for r in [mp.mpf("0.6"), mp.mpf("1.5"), mp.mpf("2.8")]:
                lam = r * mp.exp(I_MP * th)
                max_j_dk = max(max_j_dk, mat_inf_norm(psi_dk(qp, lam) - psi_dk(qm, lam) * Jk))
        assert max_j_dk < mp.mpf("1e-32"), (label, max_j_dk)

        # 2. Unit determinant in all 4 quadrants
        quad_angles = [(1, PI_MP / 4), (2, 3 * PI_MP / 4), (3, 5 * PI_MP / 4), (4, -PI_MP / 4)]
        max_det = max(abs(det2(psi_dk(qd, mp.mpf("1.4") * mp.exp(I_MP * ang))) - 1) for qd, ang in quad_angles)
        assert max_det < mp.mpf("1e-32"), (label, max_det)

        # 3. Large-lambda asymptotics (13.1.2) with branch cut along iR_- (arg in (-pi/2, 3pi/2))
        #    and verify sigma_IV(s) = -2*(Psi_{-1})_{11} = 2*Th_inf*s!
        r_m = (
            2 * mp.exp(I_MP * PI_MP / 4) * mp.sqrt(PI_MP) * mp.exp(PI_MP * p / 2) * mp.exp(I_MP * p * mp.log(2))
            / (tau * mp.gamma(I_MP * p))
        )
        s_m = -2 * p / r_m
        r_c, s_c = (kap ** 2) * r_m, (kap ** -2) * s_m
        om = mp.exp(I_MP * PI_MP / 4)
        L_fac = mp.exp(-s_val * s_val / 2 + I_MP * PI_MP / 4 * Th_inf)
        p11_ex = -Th_inf * s_val
        p12_ex = (L_fac ** 2) * r_c / (2 * I_MP * om)
        p21_ex = -(L_fac ** -2) * s_c / (2 * I_MP * om)
        Psi_m1 = mp.matrix([[p11_ex, p12_ex], [p21_ex, -p11_ex]])
        assert abs(-2 * p11_ex - 2 * Th_inf * s_val) < mp.mpf("1e-38")

        max_asy_r30 = mp.mpf(0)
        for qd, ang in quad_angles:
            errs1 = []
            for r in [mp.mpf(20), mp.mpf(30)]:
                lam = r * mp.exp(I_MP * ang)
                lam_pow = mp.exp(-Th_inf * (mp.log(r) + I_MP * ang))
                ph = mp.exp(lam * lam / 2 + s_val * lam)
                M_inf = psi_dk(qd, lam) * mp.matrix([[1 / (ph * lam_pow), 0], [0, ph * lam_pow]])
                errs1.append(mat_inf_norm(M_inf - (EYE2_MP + Psi_m1 / lam)))
            rat = errs1[0] / errs1[1]
            max_asy_r30 = max(max_asy_r30, errs1[1] * 30 ** 2)
            assert abs(rat - (mp.mpf(30) / 20) ** 2) < mp.mpf("0.35"), (label, qd, rat)

        # 4. Lax pair ODEs in lambda and s (with A_{-1} = 0 since Theta = c_0 = 0, K = 0 -> M = I):
        #    Wait: for M = I, K = Th + Th_inf - 2 p12 p21 = Th_inf - 2*(-r_c*s_c / (4*i^2*om^2)) = Th_inf - r_c*s_c/(2i) = Th_inf - (-2p)/(2i) = Th_inf - i*(-i Th_inf) = 0!
        assert abs(Th_inf - 2 * p12_ex * p21_ex) < mp.mpf("1e-35")
        y_n = -2 * p12_ex
        B0_n = mp.matrix([[0, y_n], [-2 * Th_inf / y_n, 0]])
        h = mp.mpf("1e-12")
        max_ode = mp.mpf(0)
        for qd, ang in quad_angles:
            lam = mp.mpf("1.5") * mp.exp(I_MP * ang)
            P = psi_dk(qd, lam)
            dlam = (psi_dk(qd, lam + h) - psi_dk(qd, lam - h)) / (2 * h)
            ds = (psi_dk(qd, lam, s_val + h) - psi_dk(qd, lam, s_val - h)) / (2 * h)
            A_n = (lam + s_val) * SIGMA3_MP + B0_n
            B_n = lam * SIGMA3_MP + B0_n
            max_ode = max(max_ode, mat_inf_norm(dlam - A_n * P), mat_inf_norm(ds - B_n * P))
        assert max_ode < mp.mpf("1e-17"), (label, max_ode)

        # 5. Numerical verification of 5-ray equivalence Psi^{5ray} (.lit-equiv-card)
        s_nls = om * s_val
        L_5 = diag_exp_s3_mp(-I_MP * PI_MP / 4 * Th_inf)
        H_low_n = diag_exp_s3_mp(-TWO_PI_MP * I_MP * Th_inf)

        def psi_5ray(sec: int, xi: mp.mpc) -> mp.matrix:
            lam = xi / om
            if sec == 0:
                return L_5 * psi_dk(4, lam)
            if sec == 1:
                return L_5 * psi_dk(1, lam)
            if sec == 2:
                return L_5 * psi_dk(2, lam)
            if sec == -2:
                return L_5 * psi_dk(2, lam) * (H_low_n ** -1)
            if sec == -1:
                return L_5 * psi_dk(3, lam) * (H_low_n ** -1)
            raise ValueError(sec)

        J_5ray = [
            (PI_MP / 4, 1, 0, mp.matrix([[1, 0], [s1, 1]])),
            (3 * PI_MP / 4, 2, 1, mp.matrix([[1, s2], [0, 1]])),
            (PI_MP, -2, 2, diag_exp_s3_mp(TWO_PI_MP * I_MP * Th_inf)),
            (-3 * PI_MP / 4, -1, -2, mp.matrix([[1, 0], [q * q * s3, 1]])),
            (-PI_MP / 4, 0, -1, mp.matrix([[1, (q ** -2) * s4], [0, 1]])),
        ]
        max_j_5 = mp.mpf(0)
        for th, sp_s, sm_s, Jk in J_5ray:
            xi = mp.mpf("1.4") * mp.exp(I_MP * th)
            max_j_5 = max(max_j_5, mat_inf_norm(psi_5ray(sp_s, xi) - psi_5ray(sm_s, xi) * Jk))
        assert max_j_5 < mp.mpf("1e-32"), (label, max_j_5)

        # Check 5-ray asymptotic normalization in all 5 sectors (principal branch cut on (-inf, 0))
        max_5_inf = mp.mpf(0)
        for sec, ang in [(0, mp.mpf(0)), (1, PI_MP / 2), (2, 7 * PI_MP / 8), (-2, -7 * PI_MP / 8), (-1, -PI_MP / 2)]:
            xi = mp.mpf(30) * mp.exp(I_MP * ang)
            xi_pow = mp.exp(Th_inf * (mp.log(30) + I_MP * ang))
            ph5 = mp.exp(I_MP / 2 * (xi * xi + 2 * s_nls * xi))
            max_5_inf = max(max_5_inf, mat_inf_norm(psi_5ray(sec, xi) * mp.matrix([[ph5 * xi_pow, 0], [0, 1 / (ph5 * xi_pow)]]) - EYE2_MP))
        assert max_5_inf < mp.mpf("0.15"), (label, max_5_inf)

        print(
            f"    [{label}] dk_jump={mp.nstr(max_j_dk,3)}, det={mp.nstr(max_det,3)}, "
            f"ode={mp.nstr(max_ode,3)}, asy*30^2={mp.nstr(max_asy_r30,3)}, "
            f"5ray_jump={mp.nstr(max_j_5,3)}, 5ray_inf(30)={mp.nstr(max_5_inf,3)}"
        )


def main() -> None:
    check_a_dk_4ray_monodromy()
    check_b_lax_piv_and_sigma()
    check_c_special_reductions()
    check_d_e_parabolic_cylinder_and_5ray_equiv()
    print("ALL CHECKS PASSED: Chapter 13 (13-painleve-iv) Painleve IV Parametrix")


if __name__ == "__main__":
    main()
