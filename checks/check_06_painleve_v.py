"""Symbolic and high-precision numerical checks for Chapter 6: Painleve V parametrix."""

import sympy as sp
import mpmath as mp

mp.mp.dps = 45

I = sp.I
pi = sp.pi
s3 = sp.Matrix([[1, 0], [0, -1]])
ID2 = sp.eye(2)
J_ROT = sp.Matrix([[0, 1], [-1, 0]])


def exp_s3(x):
    return sp.Matrix([[sp.exp(x), 0], [0, sp.exp(-x)]])


def mat_zero(M, tol_note=""):
    for r in range(M.rows):
        for c in range(M.cols):
            val = sp.simplify(M[r, c].rewrite(sp.exp))
            assert val == 0, f"Matrix entry ({r},{c}) nonzero{tol_note}: {val}"


def expr_zero(e, note=""):
    val = sp.simplify(sp.expand(e).rewrite(sp.exp))
    assert val == 0, f"Expression nonzero{note}: {val}"


def check_monodromy_and_stokes():
    print("[1] Checking determinants, monodromy, Stokes factorization, sine-kernel & trivial cases...")
    alpha1, alpha2, beta1, beta2, beta0, gamma, s, zeta, x, y = sp.symbols(
        "alpha1 alpha2 beta1 beta2 beta0 gamma s zeta x y"
    )
    alpha = alpha1 + alpha2
    beta = beta1 + beta2

    J0 = sp.Matrix([
        [sp.exp(2 * I * pi * beta2), -sp.exp(-I * pi * (alpha1 - alpha2))],
        [sp.exp(I * pi * (alpha1 - alpha2)), 0],
    ])
    J1 = sp.Matrix([[1, -sp.exp(-I * pi * alpha)], [0, 1]])
    J2 = sp.Matrix([[1, sp.exp(I * pi * (alpha - 2 * beta))], [0, 1]])
    J3 = exp_s3(-2 * I * pi * beta)
    J4 = sp.Matrix([[1, 0], [-sp.exp(-I * pi * (alpha + 2 * beta)), 1]])
    J5 = sp.Matrix([[1, 0], [sp.exp(I * pi * alpha), 1]])

    for k, Jk in enumerate([J0, J1, J2, J3, J4, J5]):
        expr_zero(Jk.det() - 1, f" det(J{k}) - 1")

    c1 = sp.exp(I * pi * (2 * beta2 - alpha2)) * (
        sp.exp(I * pi * (alpha1 + 2 * beta1)) - sp.exp(-I * pi * alpha1)
    )
    c1_sin = 2 * I * sp.exp(I * pi * (beta1 + 2 * beta2 - alpha2)) * sp.sin(pi * (alpha1 + beta1))
    expr_zero(c1 - c1_sin, " c1 trig identity")

    c2 = sp.exp(I * pi * alpha1) * (
        sp.exp(I * pi * (alpha2 + 2 * beta2)) - sp.exp(-I * pi * alpha2)
    )
    c2_sin = 2 * I * sp.exp(I * pi * (alpha1 + beta2)) * sp.sin(pi * (alpha2 + beta2))
    expr_zero(c2 - c2_sin, " c2 trig identity")

    # Local jump products (counterclockwise from Omega_+)
    M_m1 = J2 * J3 * J4 * J0
    M_m1_exp = sp.Matrix([[sp.exp(2 * I * pi * alpha1), 0], [c1, sp.exp(-2 * I * pi * alpha1)]])
    mat_zero(M_m1 - M_m1_exp, " M_{-1}")

    M_p1 = J0.inv() * J5 * J1
    M_p1_exp = sp.Matrix([[sp.exp(2 * I * pi * alpha2), 0], [c2, sp.exp(-2 * I * pi * alpha2)]])
    mat_zero(M_p1 - M_p1_exp, " M_{+1}")

    # ODE monodromies (analytic continuation counterclockwise from Omega_+)
    M_m1_ode = J0.inv() * J4.inv() * J3.inv() * J2.inv()
    M_p1_ode = J1.inv() * J5.inv() * J0
    mat_zero(M_m1_ode - M_m1.inv(), " M_{-1}^{ODE}")
    mat_zero(M_p1_ode - M_p1.inv(), " M_{+1}^{ODE}")

    # Global cyclic product at infinity
    M_inf = J2 * J3 * J4 * J5 * J1
    mat_zero(M_inf - M_m1 * M_p1, " M_inf = M_{-1} M_{+1}")
    M_inf_ode = J1.inv() * J5.inv() * J4.inv() * J3.inv() * J2.inv()
    mat_zero(M_inf_ode - M_p1_ode * M_m1_ode, " M_inf^{ODE} = M_{+1}^{ODE} M_{-1}^{ODE}")
    expr_zero(M_inf_ode.trace() - 2 * sp.cos(2 * pi * alpha), " Tr(M_inf^{ODE})")

    # Stokes factorization at infinity (basepoint Omega_R)
    s1 = -2 * I * sp.exp(-I * pi * beta) * sp.sin(pi * (alpha - beta))
    s2 = -2 * I * sp.exp(-I * pi * beta) * sp.sin(pi * (alpha + beta))
    S1_ode = sp.Matrix([[1, s1], [0, 1]])
    S2_ode = sp.Matrix([[1, 0], [s2, 1]])
    D_inf_ode = exp_s3(2 * I * pi * beta)
    mat_zero(J2.inv() * J1.inv() - S1_ode, " S1^{ODE}")
    mat_zero(J5.inv() * J4.inv() - S2_ode, " S2^{ODE}")
    mat_zero(J1 * M_inf_ode * J1.inv() - S2_ode * D_inf_ode * S1_ode, " Stokes factorization")

    # Local endpoint model factors L_{-1} and L_{+1}
    for j, (aj, bj, cj, Mode) in enumerate(
        [(alpha1, beta1, c1, M_m1_ode), (alpha2, beta2, c2, M_p1_ode)], start=1
    ):
        kappa_j = cj / (sp.exp(2 * I * pi * aj) - sp.exp(-2 * I * pi * aj))
        E_j = sp.Matrix([[1, 0], [-kappa_j, 1]])
        mat_zero(E_j.inv() * exp_s3(-2 * I * pi * aj) * E_j - Mode, f" L_{j} generic monodromy")

        # Half-integer / integer log cases (m = 0, 1, 2, 3)
        for m in range(4):
            a_val = sp.Rational(m, 2)
            cj_m = cj.subs(aj, a_val)
            mu_j = -((-1) ** m) * cj_m / (2 * I * pi)
            M_log = ((-1) ** m) * sp.Matrix([[1, 0], [2 * I * pi * mu_j, 1]])
            mat_zero(M_log - Mode.subs(aj, a_val), f" L_{j} log monodromy m={m}")

        # Non-logarithmic integer-sum cases alpha_j + beta_j in {-1, 0, 1}
        for k_int in [-1, 0, 1]:
            expr_zero(cj.subs(bj, k_int - aj), f" c_{j} vanishes for alpha+beta={k_int}")

    # Pure-jump / sine-kernel specialization: alpha1 = alpha2 = 0, beta1 = -beta0, beta2 = beta0
    sub_sk = {alpha1: 0, alpha2: 0, beta1: -beta0, beta2: beta0}
    J0_sk = sp.Matrix([[1 - gamma, -1], [1, 0]])
    J1_sk = sp.Matrix([[1, -1], [0, 1]])
    J2_sk = sp.Matrix([[1, 1], [0, 1]])
    J4_sk = sp.Matrix([[1, 0], [-1, 1]])
    J5_sk = sp.Matrix([[1, 0], [1, 1]])
    sub_gam = {sp.exp(2 * I * pi * beta0): 1 - gamma}
    mat_zero(J0.subs(sub_sk).subs(sub_gam) - J0_sk, " J0 sine-kernel")
    mat_zero(J1.subs(sub_sk) - J1_sk, " J1 sine-kernel")
    mat_zero(J2.subs(sub_sk) - J2_sk, " J2 sine-kernel")
    mat_zero(J3.subs(sub_sk) - ID2, " J3 sine-kernel")
    mat_zero(J4.subs(sub_sk) - J4_sk, " J4 sine-kernel")
    mat_zero(J5.subs(sub_sk) - J5_sk, " J5 sine-kernel")
    expr_zero(c1.subs(sub_sk).rewrite(sp.exp).expand().subs(sub_gam) - gamma, " c1 sine-kernel")
    expr_zero(c2.subs(sub_sk).rewrite(sp.exp).expand().subs(sub_gam) + gamma, " c2 sine-kernel")
    mat_zero(J2_sk * J4_sk * J0_sk - sp.Matrix([[1, 0], [gamma, 1]]), " M_{-1} sine-kernel")
    mat_zero(J0_sk.inv() * J5_sk * J1_sk - sp.Matrix([[1, 0], [-gamma, 1]]), " M_{+1} sine-kernel")
    mat_zero(J2_sk * J4_sk * J5_sk * J1_sk - ID2, " M_inf sine-kernel")

    # IIKS transformation Y(s*zeta/2) = s3 * Psi * H * exp(-I*s*zeta*s3/2) * s3
    H_p = sp.Matrix([[1, 1], [0, 1]])
    H_m = sp.Matrix([[1, 0], [1, 1]])
    mat_zero(J1_sk * H_p - ID2, " IIKS cancel Gamma_1")
    mat_zero(H_p.inv() * J2_sk - ID2, " IIKS cancel Gamma_2")
    mat_zero(J4_sk * H_m - ID2, " IIKS cancel Gamma_4")
    mat_zero(H_m.inv() * J5_sk - ID2, " IIKS cancel Gamma_5")

    lam = s * zeta / 2
    J_Y = s3 * exp_s3(I * lam) * H_m.inv() * J0_sk * H_p * exp_s3(-I * lam) * s3
    f_vec = sp.Matrix([sp.exp(I * lam), sp.exp(-I * lam)]) / (2 * I * pi)
    g_vec = sp.Matrix([sp.exp(-I * lam), -sp.exp(I * lam)])
    J_IIKS = ID2 - 2 * I * pi * gamma * (f_vec * g_vec.T)
    mat_zero(J_Y - J_IIKS, " IIKS jump matrix")
    expr_zero((f_vec.T * g_vec)[0], " f^T g = 0")
    fx = f_vec.subs(lam, x)
    gy = g_vec.subs(lam, y)
    expr_zero((fx.T * gy)[0] / (x - y) - sp.sin(x - y) / (pi * (x - y)), " sine kernel")

    # Hard-gap gamma = 1 check
    mat_zero(J_IIKS.subs(gamma, 1) - sp.Matrix([[0, sp.exp(2 * I * lam)], [-sp.exp(-2 * I * lam), 2]]), " gamma=1 IIKS")
    assert J_IIKS.subs(gamma, 1).det() == 1

    # Trivial case alpha1 = alpha2 = beta1 = beta2 = 0
    sub0 = {alpha1: 0, alpha2: 0, beta1: 0, beta2: 0}
    E_s = exp_s3(I * s * zeta / 2)
    Psi_p = E_s * sp.Matrix([[1, -1], [0, 1]])
    Psi_m = E_s * sp.Matrix([[1, 0], [-1, 1]])
    Psi_LR = E_s
    mat_zero(Psi_m.inv() * Psi_p - J0.subs(sub0), " trivial J0")
    mat_zero(Psi_LR.inv() * Psi_p - J1.subs(sub0), " trivial J1")
    mat_zero(Psi_p.inv() * Psi_LR - J2.subs(sub0), " trivial J2")
    mat_zero(Psi_LR.inv() * Psi_LR - J3.subs(sub0), " trivial J3")
    mat_zero(Psi_LR.inv() * Psi_m - J4.subs(sub0), " trivial J4")
    mat_zero(Psi_m.inv() * Psi_LR - J5.subs(sub0), " trivial J5")
    print("    PASSED.")


def check_gluing_identities():
    print("[2] Checking Section 6.5 local gluing jumps, auxiliary cuts, and prefactor...")
    alpha1, alpha2, beta1, beta2, s, zeta, t, u = sp.symbols("alpha1 alpha2 beta1 beta2 s zeta t u")
    alpha = alpha1 + alpha2
    beta = beta1 + beta2
    gL, g0, gR, Q = sp.symbols("gL g0 gR Q")

    # Quotient identities q^+ / q^- = exp(I*u) and q^+ * q^- = (2*sin(u/2)/u)^2
    qp = (1 - sp.exp(I * u)) / (-I * u)
    qm = (1 - sp.exp(-I * u)) / (I * u)
    expr_zero(qp / qm - sp.exp(I * u), " q+/q- = z/zj")
    expr_zero(qp * qm - (2 * sp.sin(u / 2) / u) ** 2, " q+*q- = sinc^2")

    # Piecewise phase factors C and K
    C_R = exp_s3(I * pi * (alpha1 + alpha2) / 2)
    C_0 = exp_s3(I * pi * (alpha1 - alpha2) / 2)
    C_L = exp_s3(-I * pi * (alpha1 + alpha2) / 2)
    K_1 = ID2
    K_6 = ID2
    K_2 = exp_s3(I * pi * beta2)
    K_5 = exp_s3(-I * pi * beta2)
    K_3 = exp_s3(I * pi * beta)
    K_4 = exp_s3(-I * pi * beta)

    J0 = sp.Matrix([
        [sp.exp(2 * I * pi * beta2), -sp.exp(-I * pi * (alpha1 - alpha2))],
        [sp.exp(I * pi * (alpha1 - alpha2)), 0],
    ])
    J1 = sp.Matrix([[1, -sp.exp(-I * pi * alpha)], [0, 1]])
    J2 = sp.Matrix([[1, sp.exp(I * pi * (alpha - 2 * beta))], [0, 1]])
    J3 = exp_s3(-2 * I * pi * beta)
    J4 = sp.Matrix([[1, 0], [-sp.exp(-I * pi * (alpha + 2 * beta)), 1]])
    J5 = sp.Matrix([[1, 0], [sp.exp(I * pi * alpha), 1]])

    E_p = exp_s3(I * s * zeta / 2)
    E_m = exp_s3(-I * s * zeta / 2)

    def R_up(K, C, g):
        return K.inv() * C.inv() * J_ROT * E_p * sp.diag((Q * g) ** (-1), Q * g)

    def R_dn(K, C, g):
        return K.inv() * C.inv() * E_m * sp.diag((Q * g) ** (-1), Q * g)

    # Auxiliary vertical lines Re(zeta) = +-1: must produce I
    # Re(zeta) = +1, Im > 0: + is Omega_2 (g0), - is Omega_1 (gR); gR/g0 = exp(I*pi*(alpha2 - beta2))
    mat_zero(
        (R_up(K_1, C_R, gR).inv() * R_up(K_2, C_0, g0)).subs(g0, gR * sp.exp(-I * pi * (alpha2 - beta2))) - ID2,
        " aux line +1, Im>0",
    )
    # Re(zeta) = +1, Im < 0: + is Omega_6 (gR), - is Omega_5 (g0); g0/gR = exp(I*pi*(alpha2 + beta2))
    mat_zero(
        (R_dn(K_5, C_0, g0).inv() * R_dn(K_6, C_R, gR)).subs(g0, gR * sp.exp(I * pi * (alpha2 + beta2))) - ID2,
        " aux line +1, Im<0",
    )
    # Re(zeta) = -1, Im > 0: + is Omega_3 (gL), - is Omega_2 (g0); g0/gL = exp(I*pi*(alpha1 - beta1))
    mat_zero(
        (R_up(K_2, C_0, g0).inv() * R_up(K_3, C_L, gL)).subs(g0, gL * sp.exp(I * pi * (alpha1 - beta1))) - ID2,
        " aux line -1, Im>0",
    )
    # Re(zeta) = -1, Im < 0: + is Omega_5 (g0), - is Omega_4 (gL); gL/g0 = exp(I*pi*(alpha1 + beta1))
    mat_zero(
        (R_dn(K_4, C_L, gL).inv() * R_dn(K_5, C_0, g0)).subs(g0, gL * sp.exp(-I * pi * (alpha1 + beta1))) - ID2,
        " aux line -1, Im<0",
    )

    # All 7 physical contour arcs (oriented left-to-right in zeta)
    # Middle arc (-1, 1): J_T = [[exp(I*s*zeta), Q^2*g0^2], [0, exp(-I*s*zeta)]]
    mat_zero(
        R_dn(K_5, C_0, g0).inv() * J0 * R_up(K_2, C_0, g0)
        - sp.Matrix([[sp.exp(I * s * zeta), Q ** 2 * g0 ** 2], [0, sp.exp(-I * s * zeta)]]),
        " P jump on (-1,1)",
    )
    # Left arc (-inf, -1): Psi has jump J3^{-1} left-to-right
    mat_zero(
        R_dn(K_4, C_L, gL).inv() * J3.inv() * R_up(K_3, C_L, gL)
        - sp.Matrix([[0, Q ** 2 * gL ** 2], [-(Q ** 2 * gL ** 2) ** (-1), 0]]),
        " P jump on (-inf,-1)",
    )
    # Right arc (1, inf): Psi continuous
    mat_zero(
        R_dn(K_6, C_R, gR).inv() * R_up(K_1, C_R, gR)
        - sp.Matrix([[0, Q ** 2 * gR ** 2], [-(Q ** 2 * gR ** 2) ** (-1), 0]]),
        " P jump on (1,inf)",
    )
    # Four lens arcs (left-to-right)
    mat_zero(
        R_up(K_1, C_R, gR).inv() * J1 * R_up(K_1, C_R, gR)
        - sp.Matrix([[1, 0], [sp.exp(I * s * zeta) / (Q ** 2 * gR ** 2), 1]]),
        " P jump on Gamma_1",
    )
    mat_zero(
        R_up(K_3, C_L, gL).inv() * J2.inv() * R_up(K_3, C_L, gL)
        - sp.Matrix([[1, 0], [sp.exp(I * s * zeta) / (Q ** 2 * gL ** 2), 1]]),
        " P jump on Gamma_2",
    )
    mat_zero(
        R_dn(K_4, C_L, gL).inv() * J4.inv() * R_dn(K_4, C_L, gL)
        - sp.Matrix([[1, 0], [sp.exp(-I * s * zeta) / (Q ** 2 * gL ** 2), 1]]),
        " P jump on Gamma_4",
    )
    mat_zero(
        R_dn(K_6, C_R, gR).inv() * J5 * R_dn(K_6, C_R, gR)
        - sp.Matrix([[1, 0], [sp.exp(-I * s * zeta) / (Q ** 2 * gR ** 2), 1]]),
        " P jump on Gamma_5",
    )

    # Matching expansion (1 + 1/zeta)^(-beta1) (1 - 1/zeta)^(-beta2)
    eps = sp.Symbol("eps")
    prod_ser = sp.series((1 + eps) ** (-beta1) * (1 - eps) ** (-beta2), eps, 0, 2).removeO()
    expr_zero(prod_ser - (1 + (beta2 - beta1) * eps), " matching diagonal eps term")
    print("    PASSED.")


def check_lax_and_sigma():
    print("[3] Checking zero-curvature Lax pair, sigma-form, JMO form, Hamiltonian & PV ODE...")
    s, zeta, alpha1, alpha2, beta1, beta2, beta0, t = sp.symbols(
        "s zeta alpha1 alpha2 beta1 beta2 beta0 t"
    )
    beta = beta1 + beta2

    u1 = sp.Function("u1")(s)
    v1 = sp.Function("v1")(s)
    w1 = sp.Function("w1")(s)
    u2 = sp.Function("u2")(s)
    v2 = sp.Function("v2")(s)
    w2 = sp.Function("w2")(s)

    Am1 = sp.Matrix([[u1, v1], [w1, -u1]])
    A1 = sp.Matrix([[u2, v2], [w2, -u2]])
    B0 = (Am1 + A1 - beta * s3) / s
    A = I * s * s3 / 2 + Am1 / (zeta + 1) + A1 / (zeta - 1)
    B = I * zeta * s3 / 2 + B0

    expr_zero(A.trace(), " Tr(A)")
    expr_zero(B.trace(), " Tr(B)")

    # Zero curvature d_s A - d_zeta B + [A, B] = 0
    ZC = sp.diff(A, s) - sp.diff(B, zeta) + (A * B - B * A)
    ZC_poly = sp.expand(ZC * (zeta + 1) * (zeta - 1))

    ode_Am1 = (B0 - I * s3 / 2) * Am1 - Am1 * (B0 - I * s3 / 2)
    ode_A1 = (B0 + I * s3 / 2) * A1 - A1 * (B0 + I * s3 / 2)
    expected_poly = sp.expand(
        (sp.diff(Am1, s) - ode_Am1) * (zeta - 1) + (sp.diff(A1, s) - ode_A1) * (zeta + 1)
    )
    # Using u1 + u2 = beta, the constant term vanishes identically
    mat_zero((ZC_poly - expected_poly).subs(u2, beta - u1), " ZC == Lax ODEs")

    # Conservation laws
    subs_ode = {
        sp.diff(u1, s): ode_Am1[0, 0],
        sp.diff(v1, s): ode_Am1[0, 1],
        sp.diff(w1, s): ode_Am1[1, 0],
        sp.diff(u2, s): ode_A1[0, 0],
        sp.diff(v2, s): ode_A1[0, 1],
        sp.diff(w2, s): ode_A1[1, 0],
    }
    expr_zero(sp.diff(u1 + u2, s).subs(subs_ode), " d(u1+u2)/ds")
    expr_zero(sp.diff(Am1.det(), s).subs(subs_ode), " d(det A_{-1})/ds")
    expr_zero(sp.diff(A1.det(), s).subs(subs_ode), " d(det A_1)/ds")

    # Derivative of sigma = (I*s/2)*Tr(s3*(A1 - Am1)) + Tr(Am1*A1) + alpha1^2 + alpha2^2 - beta^2
    sig_A = (I * s / 2) * (s3 * (A1 - Am1)).trace() + (Am1 * A1).trace() + alpha1 ** 2 + alpha2 ** 2 - beta ** 2
    expr_zero(
        sp.diff(sig_A, s).subs(subs_ode).subs(u2, beta - u1) - (I / 2) * (s3 * (A1 - Am1)).trace().subs(u2, beta - u1),
        " d(sigma)/ds = I*(A1 - Am1)_{11}",
    )

    # Algebraic equivalence to symmetric sigma-form of PV
    sig, sigp, sigpp = sp.symbols("sig sigp sigpp")
    u1_s = (beta + I * sigp) / 2
    u2_s = (beta - I * sigp) / 2
    v1w1 = alpha1 ** 2 - u1_s ** 2
    v2w2 = alpha2 ** 2 - u2_s ** 2
    sum_vw = (sig - s * sigp) - v1w1 - v2w2
    diff_vw = -I * s * sigpp / 2
    # Check sum_vw formula and (u1_s*u2_s*2 + sum_vw) == Tr(Am1*A1)
    expr_zero(
        2 * sum_vw - (2 * (sig - s * sigp) - sigp ** 2 + beta ** 2 - 2 * alpha1 ** 2 - 2 * alpha2 ** 2),
        " 2(v1w2+v2w1)",
    )
    expr_zero(
        2 * u1_s * u2_s + sum_vw - (sig - s * sigp + beta ** 2 - alpha1 ** 2 - alpha2 ** 2),
        " Tr(Am1*A1)",
    )
    # Check ODE identity: diff_vw^2 == sum_vw^2 - 4*v1w1*v2w2
    ode_sym = (s * sigpp) ** 2 - (
        ((sigp - I * beta) ** 2 + 4 * alpha1 ** 2) * ((sigp + I * beta) ** 2 + 4 * alpha2 ** 2)
        - (2 * (sig - s * sigp) - sigp ** 2 + beta ** 2 - 2 * alpha1 ** 2 - 2 * alpha2 ** 2) ** 2
    )
    expr_zero(4 * (diff_vw ** 2 - (sum_vw ** 2 - 4 * v1w1 * v2w2)) + ode_sym, " symmetric sigma-ODE")

    # Equivalence to Jimbo-Miwa-Okamoto sigma-form in t = 2*I*s
    zt, ztp, ztpp = sp.symbols("zt ztp ztpp")
    nu0 = 0
    nu1 = -2 * alpha1
    nu2 = beta - alpha1 + alpha2
    nu3 = beta - alpha1 - alpha2
    sub_jmo = {
        s: -I * t / 2,
        sig: zt - (alpha1 - beta / 2) * t - ((beta - alpha1) ** 2 - alpha2 ** 2),
        sigp: 2 * I * (ztp - (alpha1 - beta / 2)),
        sigpp: -4 * ztpp,
    }
    jmo_ode = (t * ztpp) ** 2 - (
        (zt - t * ztp + 2 * ztp ** 2 + (nu0 + nu1 + nu2 + nu3) * ztp) ** 2
        - 4 * (ztp + nu0) * (ztp + nu1) * (ztp + nu2) * (ztp + nu3)
    )
    expr_zero(ode_sym.subs(sub_jmo) / (-4) - jmo_ode, " JMO sigma-form")

    # Canonical Hamiltonian H(y, P, t) and PV ODE for y(t) = -v0/v1
    yf = sp.Function("y")(t)
    Pf = sp.Function("P")(t)
    v1_sym = sp.Symbol("v1_sym")
    u0_y = Pf + beta * yf / (yf - 1)
    u1_y = beta - u0_y
    v0_y = -yf * v1_sym
    w0_y = (alpha1 ** 2 - u0_y ** 2) / v0_y
    w1_y = (alpha2 ** 2 - u1_y ** 2) / v1_sym

    tH = (
        (yf - 1) ** 2 / yf * Pf ** 2
        - t * Pf
        - beta * t * yf / (yf - 1)
        - yf * alpha2 ** 2
        - alpha1 ** 2 / yf
        + alpha1 ** 2
        + alpha2 ** 2
        - beta ** 2
    )
    # Match tH + beta*t/2 with sig_A at s = -I*t/2
    sig_y = (
        t * (beta / 2 - u0_y)
        + 2 * u0_y * u1_y
        + v0_y * w1_y
        + v1_sym * w0_y
        + alpha1 ** 2
        + alpha2 ** 2
        - beta ** 2
    )
    expr_zero(sp.together(sig_y - (tH + beta * t / 2)), " sigma = tH + beta*t/2")

    # Hamilton equations vs t-rescaled Lax ODEs
    dv0_t = -2 * u0_y * (v0_y + v1_sym) / t
    dv1_t = -2 * u1_y * (v0_y + v1_sym) / t + v1_sym
    du0_t = (v1_sym * w0_y - v0_y * w1_y) / t
    dy_lax = sp.simplify(-(dv0_t * v1_sym - v0_y * dv1_t) / v1_sym ** 2)
    dy_ham = sp.simplify(yf * sp.diff(tH, Pf) / t)
    expr_zero(sp.together(dy_lax - dy_ham), " dy/dt Hamilton equation")
    dP_lax = sp.simplify(du0_t + beta * dy_lax / (yf - 1) ** 2)
    dP_ham = sp.simplify(-yf * sp.diff(tH, yf) / t)
    expr_zero(sp.together(dP_lax - dP_ham), " dP/dt Hamilton equation")
    expr_zero(
        sp.together(
            sp.diff(tH, t).subs({sp.diff(yf, t): dy_ham, sp.diff(Pf, t): dP_ham}) + u0_y
        ),
        " d(tH)/dt = -u0",
    )

    # Eliminate P to recover canonical PV ODE
    P_expr = t * (sp.diff(yf, t) + yf) / (2 * (yf - 1) ** 2)
    pv_res = sp.diff(P_expr, t) - dP_ham.subs(Pf, P_expr)
    pv_rhs = (
        (1 / (2 * yf) + 1 / (yf - 1)) * sp.diff(yf, t) ** 2
        - sp.diff(yf, t) / t
        + (yf - 1) ** 2 / t ** 2 * (2 * alpha2 ** 2 * yf - 2 * alpha1 ** 2 / yf)
        - (1 + 2 * beta) * yf / t
        - yf * (yf + 1) / (2 * (yf - 1))
    )
    pv_std = sp.diff(yf, t, 2) - pv_rhs
    expr_zero(sp.together(pv_res / (t / (2 * (yf - 1) ** 2)) - pv_std), " canonical PV for y(t)")

    # Reciprocal y_tilde = 1/y satisfies PV(2*alpha1^2, -2*alpha2^2, 1+2*beta, -1/2)
    ytilde = sp.Function("ytilde")(t)
    pv_recip_rhs = (
        (1 / (2 * ytilde) + 1 / (ytilde - 1)) * sp.diff(ytilde, t) ** 2
        - sp.diff(ytilde, t) / t
        + (ytilde - 1) ** 2 / t ** 2 * (2 * alpha1 ** 2 * ytilde - 2 * alpha2 ** 2 / ytilde)
        + (1 + 2 * beta) * ytilde / t
        - ytilde * (ytilde + 1) / (2 * (ytilde - 1))
    )
    pv_from_inv = pv_std.subs(yf, 1 / ytilde).doit()
    expr_zero(sp.together(pv_from_inv * (-ytilde ** 2) - (sp.diff(ytilde, t, 2) - pv_recip_rhs)), " PV for 1/y")

    # Elementary solution y(t) = exp(-t) at alpha1 = alpha2 = beta = 0
    expr_zero(pv_std.subs({alpha1: 0, alpha2: 0, beta1: 0, beta2: 0}).subs(yf, sp.exp(-t)).doit(), " y=exp(-t) solves PV")

    # Sine-kernel reduction alpha1 = alpha2 = beta = 0
    jmms = (s * sigpp) ** 2 + 4 * (s * sigp - sig) * (s * sigp - sig + sigp ** 2)
    expr_zero(ode_sym.subs({alpha1: 0, alpha2: 0, beta1: 0, beta2: 0}) - jmms, " JMMS specialization")

    # Small-s confluent point (s = 0)
    alpha = alpha1 + alpha2
    expr_zero(
        ode_sym.subs({s: 0, sig: alpha ** 2 - beta ** 2, sigp: I * beta * (alpha2 - alpha1) / alpha}),
        " confluent s=0 point",
    )

    # Large-s sine-kernel oscillatory balance for gamma < 1 (incl. d0 = 2*I*beta0^3 and s^(-4*beta0) phase)
    cp, cm, E = sp.symbols("cp cm E")
    d0 = 2 * I * beta0 ** 3
    sig_osc = 2 * I * beta0 * s - 2 * beta0 ** 2 + (d0 + cp * E + cm / E) / s
    # Add subleading s^(-2) harmonic correction R1*(E+1/E)/s^2 (R1 = 4*I*beta0^3) to check O(s^-1) balance
    R1 = 4 * I * beta0 ** 3
    sig_osc2 = sig_osc + (R1 * (E + 1 / E) / 2) / s ** 2
    def d_osc(f):
        return sp.diff(f, s) + (2 * I - 4 * beta0 / s) * E * sp.diff(f, E)
    sig_osc_p = d_osc(sig_osc2)
    sig_osc_pp = d_osc(sig_osc_p)
    res_osc = sp.expand(jmms.subs({sig: sig_osc2, sigp: sig_osc_p, sigpp: sig_osc_pp}))
    res_osc_s0 = sp.Poly(sp.expand(res_osc * s ** 8), s).coeff_monomial(s ** 8)
    expr_zero(res_osc_s0 - (64 * cp * cm - 16 * beta0 ** 4), " large-s oscillatory amplitude (O(1))")
    # Also check O(s^-1) vanishes once cp*cm = beta0^4/4 (substitute cm = beta0^4/(4*cp))
    # First check d0, log-phase -4*beta0, and R1 balance on the real cosine slice cp = cm = beta0^2/2
    res_osc_sym = sp.expand(res_osc.subs({cp: -beta0 ** 2 / 2, cm: -beta0 ** 2 / 2}))
    res_osc_sm1 = sp.Poly(sp.expand(res_osc_sym * s ** 8), s).coeff_monomial(s ** 7)
    expr_zero(res_osc_sm1, " large-s oscillatory balance (O(s^-1) with d0 & s^(-4*beta0))")

    # Large-s Dyson expansion for gamma = 1: sigma = -s^2/4 - 1/4 - 1/(4*s^2)
    sig_dyson = -s ** 2 / 4 - sp.Rational(1, 4) - 1 / (4 * s ** 2)
    res_dyson = sp.expand(
        jmms.subs({sig: sig_dyson, sigp: sp.diff(sig_dyson, s), sigpp: sp.diff(sig_dyson, s, 2)})
    )
    assert sp.Poly(res_dyson * s ** 8, s).degree() <= 6, f"Unexpected Dyson residual: {res_dyson}"
    print("    PASSED.")


def check_asymptotic_expansion():
    print("[4] Checking asymptotic expansion M(zeta) = I + Psi1/zeta + Psi2/zeta^2 + Psi3/zeta^3...")
    s, beta, eps = sp.symbols("s beta eps")
    p11, p12, p21 = sp.symbols("p11 p12 p21")
    p11d, p12d, p21d = sp.symbols("p11d p12d p21d")
    q11, q12, q21, q22 = sp.symbols("q11 q12 q21 q22")
    r11, r12, r21, r22 = sp.symbols("r11 r12 r21 r22")

    Psi1 = sp.Matrix([[p11, p12], [p21, -p11]])
    Psi1d = sp.Matrix([[p11d, p12d], [p21d, -p11d]])
    Psi2 = sp.Matrix([[q11, q12], [q21, q22]])
    Psi3 = sp.Matrix([[r11, r12], [r21, r22]])

    def trunc(M, deg):
        def _t(e):
            if e == 0:
                return sp.Integer(0)
            p = sp.Poly(sp.expand(e), eps)
            return sp.expand(sum(c * eps ** k for (k,), c in p.terms() if k <= deg))
        return M.applyfunc(_t)

    X = Psi1 * eps + Psi2 * eps ** 2 + Psi3 * eps ** 3
    M = ID2 + X
    M_inv = trunc(ID2 - X + X * X - X * X * X, 3)
    mat_zero(trunc(M * M_inv - ID2, 3), " M * M_inv = I mod eps^4")

    # det(M) = 1 mod eps^3 constrains Tr(Psi2) = -det(Psi1) = p11^2 + p12*p21
    det_ser = sp.Poly(sp.expand(M.det() - 1), eps)
    expr_zero(det_ser.coeff_monomial(eps), " det coeff eps^1")
    q22_sol = -q11 + p11 ** 2 + p12 * p21
    expr_zero(det_ser.coeff_monomial(eps ** 2).subs(q22, q22_sol), " det coeff eps^2")

    # A_ser = (d_zeta M + M*(beta*s3*eps + I*s*s3/2)) * M_inv, d_zeta = -eps^2 d_eps
    dM_dzeta = -eps ** 2 * sp.diff(M, eps)
    A_ser = trunc((dM_dzeta + M * (beta * s3 * eps + I * s * s3 / 2)) * M_inv, 2)
    A_c0 = A_ser.applyfunc(lambda e: sp.Poly(e, eps).coeff_monomial(1))
    A_c1 = A_ser.applyfunc(lambda e: sp.Poly(e, eps).coeff_monomial(eps))
    A_c2 = A_ser.applyfunc(lambda e: sp.Poly(e, eps).coeff_monomial(eps ** 2))

    comm_s3_P1 = s3 * Psi1 - Psi1 * s3
    comm_s3_P2 = s3 * Psi2 - Psi2 * s3
    mat_zero(A_c0 - I * s * s3 / 2, " A coeff eps^0")
    mat_zero(A_c1 - (beta * s3 - I * s / 2 * comm_s3_P1), " A coeff eps^1")
    mat_zero(A_c2 - (-Psi1 - beta * comm_s3_P1 + I * s / 2 * (comm_s3_P1 * Psi1 - comm_s3_P2)), " A coeff eps^2")

    # B_ser = (d_s M + M*(I*s3/(2*eps))) * M_inv
    dM_ds = Psi1d * eps
    B_raw = (dM_ds + M * (I * s3 / (2 * eps))) * M_inv
    B_cm1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 0))
    B_c0 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 1))
    B_c1 = B_raw.applyfunc(lambda e: sp.expand(e * eps).coeff(eps, 2))

    mat_zero(B_cm1 - I * s3 / 2, " B coeff eps^{-1}")
    mat_zero(B_c0 - (-I / 2 * comm_s3_P1), " B coeff eps^0")
    mat_zero(B_c1 - (Psi1d + I / 2 * (comm_s3_P1 * Psi1 - comm_s3_P2)), " B coeff eps^1")

    # (1,1) entry of B_c1 = 0 gives p11' = -I*p12*p21
    expr_zero(B_c1[0, 0] - (p11d + I * p12 * p21), " p11' = -I*p12*p21")

    # Using B_c1 = 0, A_c2 = -(s*Psi1)' - beta*[s3, Psi1]
    mat_zero(A_c2 - s * B_c1 - (-(Psi1 + s * Psi1d) - beta * comm_s3_P1), " A1 - Am1 identity")

    # 1/2 Tr(A_ser^2) = -s^2/4 + I*s*beta*eps + (sigma + beta^2)*eps^2 + O(eps^3)
    sig, sigp = sp.symbols("sig sigp")
    trA2 = sp.expand((A_c0 + A_c1 * eps + A_c2 * eps ** 2) ** 2).trace() / 2
    trA2_p = sp.Poly(trA2, eps)
    expr_zero(trA2_p.coeff_monomial(1) + s ** 2 / 4, " 1/2 Tr(A^2) eps^0")
    expr_zero(trA2_p.coeff_monomial(eps) - I * s * beta, " 1/2 Tr(A^2) eps^1")
    c2_tr = trA2_p.coeff_monomial(eps ** 2).subs(B_c1[0, 0], 0)
    # Substitute p11 = I*sig/s, p11d = (I*s*sigp - I*sig)/s^2, p12*p21 = (sig - s*sigp)/s^2
    c2_tr_sub = c2_tr.subs({p11d: -I * p12 * p21}).subs(
        {p11: I * sig / s, p21: (sig - s * sigp) / (s ** 2 * p12)}
    )
    expr_zero(sp.cancel(c2_tr_sub - (sig + beta ** 2)), " 1/2 Tr(A^2) eps^2 == sigma + beta^2")
    print("    PASSED.")


def gauss_legendre(n):
    """Return n-point Gauss-Legendre nodes and weights on [-1, 1] at current mp.mp.dps."""
    nodes = [mp.mpf(0)] * n
    weights = [mp.mpf(0)] * n
    m = (n + 1) // 2
    for idx in range(1, m + 1):
        x = mp.cos(mp.pi * (idx - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(25):
            p0 = mp.mpf(1)
            p1 = x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-(mp.mp.dps - 2)):
                break
        w = 2 / ((1 - x * x) * dp * dp)
        nodes[idx - 1] = -x
        nodes[n - idx] = x
        weights[idx - 1] = w
        weights[n - idx] = w
    return nodes, weights


def sine_kernel_val(u):
    if u == 0:
        return 1 / mp.pi
    return mp.sin(u) / (mp.pi * u)


def sine_det_and_sigma_nystrom(s_val, gamma_val, n_gl=48):
    nodes, weights = gauss_legendre(n_gl)
    half = s_val / 2
    M = mp.zeros(n_gl, n_gl)
    b = mp.zeros(n_gl, 1)
    sq_a = [mp.sqrt(half * weights[j]) for j in range(n_gl)]
    u = [half * nodes[j] for j in range(n_gl)]
    for j in range(n_gl):
        b[j] = gamma_val * sq_a[j] * sine_kernel_val(u[j] - half)
        for k in range(n_gl):
            M[j, k] = (1 if j == k else 0) - gamma_val * sq_a[j] * sq_a[k] * sine_kernel_val(u[j] - u[k])
    det_val = mp.det(M)
    rho = mp.lu_solve(M, b)
    R_aa = gamma_val / mp.pi + sum(b[j] * rho[j] for j in range(n_gl))
    sigma_val = -s_val * R_aa
    return det_val, sigma_val


def jmms_taylor_coeffs(c_val, K):
    """Exact small-s Taylor coefficients a[1..K] of sigma(s) from the JMMS ODE."""
    a = [mp.mpf(0)] * (K + 1)
    a[1] = -c_val
    a[2] = -c_val * c_val
    for k in range(3, K + 1):
        # d2[m] = coeff of s^m in s*sigma'' (m >= 1); d2[k-1] has a[k] = 0 here
        d2 = [mp.mpf(0)] * k
        for m in range(1, k):
            d2[m] = (m + 1) * m * a[m + 1]
        # d1[m] = coeff of s^m in s*sigma' - sigma (m >= 2); d1[k] has a[k] = 0 here
        d1 = [mp.mpf(0)] * (k + 1)
        for m in range(2, k):
            d1[m] = (m - 1) * a[m]
        # p1[m] = coeff of s^m in sigma' (m >= 0)
        p1 = [(m + 1) * a[m + 1] for m in range(k - 1)]
        p1_sq = [sum(p1[j] * p1[m - j] for j in range(m + 1)) for m in range(k - 1)]

        rest = sum(d2[j] * d2[k - j] for j in range(1, k))
        rest += 4 * sum(d1[j] * d1[k - j] for j in range(2, k - 1))
        rest += 4 * sum(d1[j] * p1_sq[k - j] for j in range(2, k))
        a[k] = rest / (4 * c_val * c_val * (k - 1) ** 2)
    return a


def check_numerical_sine_kernel():
    print("[5] Checking sine-kernel Taylor expansion & 45-digit Nystrom determinant/sigma...")
    # First check closed-form rational coefficients a[1..6] symbolically
    c_sym = sp.Symbol("c")
    a_sym = [sp.Integer(0)] * 7
    a_sym[1] = -c_sym
    a_sym[2] = -c_sym ** 2
    for k in range(3, 7):
        d2 = [sp.Integer(0)] * k
        for m in range(1, k):
            d2[m] = (m + 1) * m * a_sym[m + 1]
        d1 = [sp.Integer(0)] * (k + 1)
        for m in range(2, k):
            d1[m] = (m - 1) * a_sym[m]
        p1 = [(m + 1) * a_sym[m + 1] for m in range(k - 1)]
        p1_sq = [sum(p1[j] * p1[m - j] for j in range(m + 1)) for m in range(k - 1)]
        rest = sum(d2[j] * d2[k - j] for j in range(1, k))
        rest += 4 * sum(d1[j] * d1[k - j] for j in range(2, k - 1))
        rest += 4 * sum(d1[j] * p1_sq[k - j] for j in range(2, k))
        a_sym[k] = sp.expand(rest / (4 * c_sym ** 2 * (k - 1) ** 2))

    expected_a = [
        sp.Integer(0),
        -c_sym,
        -c_sym ** 2,
        -c_sym ** 3,
        c_sym ** 2 / 9 - c_sym ** 4,
        sp.Rational(5, 36) * c_sym ** 3 - c_sym ** 5,
        -sp.Rational(2, 225) * c_sym ** 2 + c_sym ** 4 / 6 - c_sym ** 6,
    ]
    for k in range(1, 7):
        assert sp.expand(a_sym[k] - expected_a[k]) == 0, f"a[{k}] mismatch: {a_sym[k]} vs {expected_a[k]}"

    # Check direct D(s; 1) expansion to s^6
    s_sym = sp.Symbol("s")
    logD_sym = sum(a_sym[k].subs(c_sym, 1 / pi) * s_sym ** k / k for k in range(1, 7))
    D_ser_sym = sp.series(sp.exp(logD_sym), s_sym, 0, 7).removeO()
    D_expected = 1 - s_sym / pi + s_sym ** 4 / (36 * pi ** 2) - s_sym ** 6 / (675 * pi ** 2)
    expr_zero(D_ser_sym - D_expected, " D(s;1) through s^6")

    # Numerical Nystrom verification at s = 0.25, 0.5 for gamma = 1 and gamma = 0.7
    K = 36
    for gamma_val in [mp.mpf(1), mp.mpf("0.7")]:
        c_val = gamma_val / mp.pi
        a = jmms_taylor_coeffs(c_val, K)
        # Check JMMS ODE residual at every power k = 3..K
        for k in range(3, K + 1):
            d2 = [mp.mpf(0)] * k
            for m in range(1, k):
                d2[m] = (m + 1) * m * a[m + 1]
            d1 = [mp.mpf(0)] * (k + 1)
            for m in range(2, k + 1):
                d1[m] = (m - 1) * a[m]
            p1 = [(m + 1) * a[m + 1] for m in range(k - 1)]
            p1_sq = [sum(p1[j] * p1[m - j] for j in range(m + 1)) for m in range(k - 1)]
            res_k = sum(d2[j] * d2[k - j] for j in range(1, k))
            res_k += 4 * sum(d1[j] * d1[k - j] for j in range(2, k - 1))
            res_k += 4 * sum(d1[j] * p1_sq[k - j] for j in range(2, k + 1))
            assert abs(res_k) < mp.mpf("1e-38"), f"ODE coeff k={k} res={res_k}"

        for s_val in [mp.mpf("0.25"), mp.mpf("0.5")]:
            det_num, sig_num = sine_det_and_sigma_nystrom(s_val, gamma_val, n_gl=48)
            sig_ser = sum(a[k] * s_val ** k for k in range(1, K + 1))
            det_ser = mp.exp(sum(a[k] * s_val ** k / k for k in range(1, K + 1)))
            err_det = abs(det_num - det_ser)
            err_sig = abs(sig_num - sig_ser)
            print(f"    gamma={gamma_val}, s={s_val}: |D_num - D_ser|={mp.nstr(err_det, 4)}, |sig_num - sig_ser|={mp.nstr(err_sig, 4)}")
            assert err_det < mp.mpf("1e-22"), f"Det mismatch: {err_det}"
            assert err_sig < mp.mpf("1e-22"), f"Sigma mismatch: {err_sig}"

    # Verify short closed-form D(s;1) = 1 - s/pi + s^4/(36*pi^2) - s^6/(675*pi^2)
    s_short = mp.mpf("0.1")
    det_num, _ = sine_det_and_sigma_nystrom(s_short, mp.mpf(1), n_gl=48)
    det_6 = 1 - s_short / mp.pi + s_short ** 4 / (36 * mp.pi ** 2) - s_short ** 6 / (675 * mp.pi ** 2)
    assert abs(det_num - det_6) < mp.mpf("1e-12"), f"Short D(s;1) error: {abs(det_num - det_6)}"
    print("    PASSED.")


def m2_add(X, Y):
    return [[X[0][0] + Y[0][0], X[0][1] + Y[0][1]], [X[1][0] + Y[1][0], X[1][1] + Y[1][1]]]


def m2_sub(X, Y):
    return [[X[0][0] - Y[0][0], X[0][1] - Y[0][1]], [X[1][0] - Y[1][0], X[1][1] - Y[1][1]]]


def m2_scale(c, X):
    return [[c * X[0][0], c * X[0][1]], [c * X[1][0], c * X[1][1]]]


def m2_mul(X, Y):
    return [
        [X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
        [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]],
    ]


def m2_comm(X, Y):
    return m2_sub(m2_mul(X, Y), m2_mul(Y, X))


def m2_tr(X):
    return X[0][0] + X[1][1]


def check_numerical_general_pv():
    print("[6] Checking general 4-parameter PV Lax system & ODEs at 45 digits via power series...")
    alpha1 = mp.mpf("0.2")
    alpha2 = mp.mpf("-0.1")
    beta1 = mp.j * mp.mpf("0.15")
    beta2 = mp.j * mp.mpf("0.25")
    beta = beta1 + beta2
    s0 = mp.mpf("2.3")
    ds = mp.mpf("0.03")
    M = 30
    sig3 = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(-1)]]
    half_i_s3 = m2_scale(mp.j / 2, sig3)

    u1_0 = beta / 2 + mp.mpf("0.3")
    u2_0 = beta - u1_0
    v1_0 = mp.mpf("0.7")
    w1_0 = (alpha1 ** 2 - u1_0 ** 2) / v1_0
    v2_0 = mp.mpf("-0.4") + mp.j * mp.mpf("0.5")
    w2_0 = (alpha2 ** 2 - u2_0 ** 2) / v2_0

    Am1 = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    A1 = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    B0 = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    Am1[0] = [[u1_0, v1_0], [w1_0, -u1_0]]
    A1[0] = [[u2_0, v2_0], [w2_0, -u2_0]]
    inv_s = [((-1) ** m) / (s0 ** (m + 1)) for m in range(M + 1)]

    for m in range(M):
        bm = [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
        for j in range(m + 1):
            term = m2_add(Am1[j], A1[j])
            if j == 0:
                term = m2_sub(term, m2_scale(beta, sig3))
            bm = m2_add(bm, m2_scale(inv_s[m - j], term))
        B0[m] = bm

        rhs_m1 = m2_scale(-1, m2_comm(half_i_s3, Am1[m]))
        rhs_1 = m2_comm(half_i_s3, A1[m])
        for j in range(m + 1):
            rhs_m1 = m2_add(rhs_m1, m2_comm(B0[j], Am1[m - j]))
            rhs_1 = m2_add(rhs_1, m2_comm(B0[j], A1[m - j]))
        Am1[m + 1] = m2_scale(mp.mpf(1) / (m + 1), rhs_m1)
        A1[m + 1] = m2_scale(mp.mpf(1) / (m + 1), rhs_1)

    def eval_mat(coeffs, d):
        res = [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
        pw = mp.mpf(1)
        for m in range(len(coeffs)):
            res = m2_add(res, m2_scale(pw, coeffs[m]))
            pw *= d
        return res

    def eval_entry_derivs(coeffs, r, c, d):
        f0 = sum(coeffs[m][r][c] * d ** m for m in range(len(coeffs)))
        f1 = sum(m * coeffs[m][r][c] * d ** (m - 1) for m in range(1, len(coeffs)))
        f2 = sum(m * (m - 1) * coeffs[m][r][c] * d ** (m - 2) for m in range(2, len(coeffs)))
        return f0, f1, f2

    s_val = s0 + ds
    Am1_v = eval_mat(Am1, ds)
    A1_v = eval_mat(A1, ds)

    # Conservation laws
    assert abs(m2_tr(m2_mul(Am1_v, Am1_v)) - 2 * alpha1 ** 2) < mp.mpf("1e-40")
    assert abs(m2_tr(m2_mul(A1_v, A1_v)) - 2 * alpha2 ** 2) < mp.mpf("1e-40")
    assert abs(Am1_v[0][0] + A1_v[0][0] - beta) < mp.mpf("1e-40")
    assert abs(m2_tr(Am1_v) + m2_tr(A1_v)) < mp.mpf("1e-40")

    # Compute sigma(s), sigma'(s), sigma''(s) from series of Am1, A1
    # sigma_c[m] = coeff of ds^m in I*s*(A1 - Am1)_{11} + Tr(Am1*A1) + alpha1^2 + alpha2^2 - beta^2
    sig_c = [mp.mpf(0)] * (M + 1)
    for m in range(M + 1):
        val = mp.j * s0 * (A1[m][0][0] - Am1[m][0][0])
        if m >= 1:
            val += mp.j * (A1[m - 1][0][0] - Am1[m - 1][0][0])
        val += sum(m2_tr(m2_mul(Am1[j], A1[m - j])) for j in range(m + 1))
        if m == 0:
            val += alpha1 ** 2 + alpha2 ** 2 - beta ** 2
        sig_c[m] = val

    sig_v = sum(sig_c[m] * ds ** m for m in range(M + 1))
    sigp_v = sum(m * sig_c[m] * ds ** (m - 1) for m in range(1, M + 1))
    sigpp_v = sum(m * (m - 1) * sig_c[m] * ds ** (m - 2) for m in range(2, M + 1))

    res_sigp = abs(sigp_v - mp.j * (A1_v[0][0] - Am1_v[0][0]))
    res_sigma_ode = abs(
        (s_val * sigpp_v) ** 2
        - (
            ((sigp_v - mp.j * beta) ** 2 + 4 * alpha1 ** 2)
            * ((sigp_v + mp.j * beta) ** 2 + 4 * alpha2 ** 2)
            - (2 * (sig_v - s_val * sigp_v) - sigp_v ** 2 + beta ** 2 - 2 * alpha1 ** 2 - 2 * alpha2 ** 2) ** 2
        )
    )

    # JMO form in t = 2*I*s
    t_val = 2 * mp.j * s_val
    zt_v = sig_v + (alpha1 - beta / 2) * t_val + (beta - alpha1) ** 2 - alpha2 ** 2
    ztp_v = (-mp.j / 2) * sigp_v + (alpha1 - beta / 2)
    t_ztpp_v = (-mp.j / 2) * s_val * sigpp_v
    nu0, nu1, nu2, nu3 = mp.mpf(0), -2 * alpha1, beta - alpha1 + alpha2, beta - alpha1 - alpha2
    res_jmo = abs(
        t_ztpp_v ** 2
        - (
            (zt_v - t_val * ztp_v + 2 * ztp_v ** 2 + (nu0 + nu1 + nu2 + nu3) * ztp_v) ** 2
            - 4 * (ztp_v + nu0) * (ztp_v + nu1) * (ztp_v + nu2) * (ztp_v + nu3)
        )
    )

    # PV ODE for y(t) = -v0/v1 (exp(t/2) cancels in the ratio) and Hamiltonian check
    v0, v0p, v0pp = eval_entry_derivs(Am1, 0, 1, ds)
    v1, v1p, v1pp = eval_entry_derivs(A1, 0, 1, ds)
    u0, u0p, _ = eval_entry_derivs(Am1, 0, 0, ds)
    yv = -v0 / v1
    f_q = v0p * v1 - v0 * v1p
    ys = -f_q / (v1 ** 2)
    yss = -((v0pp * v1 - v0 * v1pp) * v1 - 2 * v1p * f_q) / (v1 ** 3)
    yt = (-mp.j / 2) * ys
    ytt = (-mp.mpf(1) / 4) * yss
    pv_rhs = (
        (1 / (2 * yv) + 1 / (yv - 1)) * yt ** 2
        - yt / t_val
        + (yv - 1) ** 2 / (t_val ** 2) * (2 * alpha2 ** 2 * yv - 2 * alpha1 ** 2 / yv)
        - (1 + 2 * beta) * yv / t_val
        - yv * (yv + 1) / (2 * (yv - 1))
    )
    res_pv = abs(ytt - pv_rhs)

    Pv = u0 - beta * yv / (yv - 1)
    tHv = (
        (yv - 1) ** 2 / yv * Pv ** 2
        - t_val * Pv
        - beta * t_val * yv / (yv - 1)
        - yv * alpha2 ** 2
        - alpha1 ** 2 / yv
        + alpha1 ** 2
        + alpha2 ** 2
        - beta ** 2
    )
    res_tH = abs(sig_v - (tHv + beta * t_val / 2))

    # Reciprocal 1/y
    yr = 1 / yv
    yrt = -yt / (yv ** 2)
    yrtt = -ytt / (yv ** 2) + 2 * yt ** 2 / (yv ** 3)
    pv_recip_rhs = (
        (1 / (2 * yr) + 1 / (yr - 1)) * yrt ** 2
        - yrt / t_val
        + (yr - 1) ** 2 / (t_val ** 2) * (2 * alpha1 ** 2 * yr - 2 * alpha2 ** 2 / yr)
        + (1 + 2 * beta) * yr / t_val
        - yr * (yr + 1) / (2 * (yr - 1))
    )
    res_pvr = abs(yrtt - pv_recip_rhs)

    print(
        f"    res_sigp={mp.nstr(res_sigp, 3)}, res_sigma_ode={mp.nstr(res_sigma_ode, 3)}, "
        f"res_jmo={mp.nstr(res_jmo, 3)}, res_pv={mp.nstr(res_pv, 3)}, "
        f"res_pvr={mp.nstr(res_pvr, 3)}, res_tH={mp.nstr(res_tH, 3)}"
    )
    for name, val in [
        ("sigp", res_sigp),
        ("sigma_ode", res_sigma_ode),
        ("jmo_ode", res_jmo),
        ("pv_ode", res_pv),
        ("pv_recip_ode", res_pvr),
        ("tH", res_tH),
    ]:
        assert val < mp.mpf("1e-35"), f"Residual {name} too large: {val}"
    print("    PASSED.")


if __name__ == "__main__":
    check_monodromy_and_stokes()
    check_gluing_identities()
    check_lax_and_sigma()
    check_asymptotic_expansion()
    check_numerical_sine_kernel()
    check_numerical_general_pv()
    print("ALL CHECKS PASSED FOR CHAPTER 6 (PAINLEVE V).")
