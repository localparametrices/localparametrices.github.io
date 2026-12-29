"""Symbolic verification for Chapter 7: Painleve XXXIV Local Parametrix."""

from __future__ import annotations

import sys
import sympy as sp


def mat_zero(M: sp.Matrix, msg: str) -> None:
    for i in range(M.rows):
        for j in range(M.cols):
            val = sp.simplify(M[i, j].rewrite(sp.exp))
            if val != 0:
                val = sp.simplify(sp.trigsimp(sp.expand(val)))
            assert val == 0, f"{msg}: entry ({i},{j}) = {val}"


def expr_zero(e: sp.Expr, msg: str) -> None:
    val = sp.simplify(e.rewrite(sp.exp))
    if val != 0:
        val = sp.simplify(sp.factor(sp.expand(val)))
    assert val == 0, f"{msg}: got {val}"


def reduce_r3(expr: sp.Expr, r: sp.Symbol) -> sp.Expr:
    num, den = sp.fraction(sp.together(expr))
    num = sp.Poly(sp.expand(num), r).rem(sp.Poly(r**3 - 2, r)).as_expr()
    den = sp.Poly(sp.expand(den), r).rem(sp.Poly(r**3 - 2, r)).as_expr()
    return sp.simplify(num / den)


def check_monodromy_and_local() -> None:
    alpha = sp.symbols("alpha", real=True)
    I = sp.I
    pi = sp.pi
    exp = sp.exp

    s3 = sp.Matrix([[1, 0], [0, -1]])
    J1 = sp.Matrix([[1, 1], [0, 1]])
    J2 = sp.Matrix([[1, 0], [-exp(I * pi * alpha), 1]])
    J3 = sp.Matrix([[0, -1], [1, 0]])
    J4 = sp.Matrix([[1, 0], [-exp(-I * pi * alpha), 1]])

    for k, Jk in enumerate([J1, J2, J3, J4], start=1):
        expr_zero(Jk.det() - 1, f"det(J{k}) != 1")

    M = J1 * J2 * J3 * J4
    M_expected = sp.Matrix([[exp(-I * pi * alpha), exp(I * pi * alpha) - 1],
                            [0, exp(I * pi * alpha)]])
    mat_zero(M - M_expected, "Cyclic monodromy M = J1 J2 J3 J4")
    expr_zero(M.det() - 1, "det(M) != 1")
    expr_zero(M.trace() - 2 * sp.cos(pi * alpha), "Tr(M) != 2 cos(pi alpha)")

    c0 = (exp(I * pi * alpha) - 1) / (exp(-I * pi * alpha) - exp(I * pi * alpha))
    c0_alt = -exp(I * pi * alpha / 2) / (2 * sp.cos(pi * alpha / 2))
    expr_zero(c0 - c0_alt, "c0 trig equivalence")

    C4 = sp.Matrix([[1, c0], [0, 1]])
    C1 = C4 * J1
    C2 = C1 * J2
    C3 = C4 * J4.inv()

    mat_zero(C1 - sp.Matrix([[1, c0 + 1], [0, 1]]), "C1 closed form")
    mat_zero(C2 - sp.Matrix([[c0 + 1, c0 + 1], [-exp(I * pi * alpha), 1]]), "C2 closed form")
    mat_zero(C3 - sp.Matrix([[-c0, c0], [exp(-I * pi * alpha), 1]]), "C3 closed form")

    for k, Ck in enumerate([C1, C2, C3, C4], start=1):
        expr_zero(Ck.det() - 1, f"det(C{k}) != 1")

    exp_pia_s3 = sp.diag(exp(I * pi * alpha), exp(-I * pi * alpha))
    exp_neg_pia_s3 = sp.diag(exp(-I * pi * alpha), exp(I * pi * alpha))
    mat_zero(C4 * J1 - C1, "Local jump Sigma_1")
    mat_zero(C1 * J2 - C2, "Local jump Sigma_2")
    mat_zero(exp_pia_s3 * C2 * J3 - C3, "Local jump Sigma_3")
    mat_zero(C3 * J4 - C4, "Local jump Sigma_4")
    mat_zero(C4.inv() * exp_neg_pia_s3 * C4 - M, "Cyclic monodromy relation C4")

    for a_even in (0, 2):
        mat_zero(M.subs(alpha, a_even) - sp.eye(2), f"M(alpha={a_even}) != I")
        expr_zero(c0_alt.subs(alpha, a_even) + sp.Rational(1, 2), f"c0(alpha={a_even}) != -1/2")

    # Schwarz symmetry for real s, alpha > -1
    mat_zero(s3 * J1.conjugate().inv() * s3 - J1, "Schwarz J1")
    mat_zero(s3 * J2.conjugate().inv() * s3 - J4, "Schwarz J2 <-> J4")
    mat_zero(s3 * J3.conjugate().inv() * s3 - J3, "Schwarz J3")
    M_pref_s = (1 / sp.sqrt(2)) * sp.Matrix([[1, I], [I, 1]])
    mat_zero(s3 * M_pref_s.conjugate() * s3 - M_pref_s, "Schwarz M")
    expr_zero(sp.conjugate(c0_alt) + (c0_alt + 1), "Schwarz c0_bar = -(c0+1)")

    # Odd alpha cyclic product uses L_+ L_-^{-1}
    logz = sp.symbols("logz")
    L_plus = sp.Matrix([[1, (I / pi) * logz], [0, 1]])
    L_minus = sp.Matrix([[1, (I / pi) * (logz + 2 * I * pi)], [0, 1]])
    for a_odd in (1, 3):
        J1o, J2o, J3o, J4o = [Jk.subs(alpha, a_odd) for Jk in (J1, J2, J3, J4)]
        Mo = J1o * J2o * J3o * J4o
        mat_zero(Mo - sp.Matrix([[-1, -2], [0, -1]]), f"M(alpha={a_odd})")
        mat_zero((-sp.eye(2)) * (L_plus * L_minus.inv()) - Mo, f"Odd alpha={a_odd} cyclic L_+ L_-^(-1)")
        Ct4 = sp.eye(2)
        Ct1 = J1o
        Ct2 = J1o * J2o
        Ct3 = J4o.inv()
        mat_zero(L_plus * Ct4 * J1o - L_plus * Ct1, f"Odd alpha={a_odd} jump Sigma_1")
        mat_zero(L_plus * Ct1 * J2o - L_plus * Ct2, f"Odd alpha={a_odd} jump Sigma_2")
        mat_zero((-L_minus * Ct2 * J3o) - L_plus * Ct3, f"Odd alpha={a_odd} jump Sigma_3")
        mat_zero(L_plus * Ct3 * J4o - L_plus * Ct4, f"Odd alpha={a_odd} jump Sigma_4")

        zeta = sp.symbols("zeta")
        Lz = sp.Matrix([[1, (I / pi) * sp.log(zeta)], [0, 1]])
        Z = sp.diag(zeta ** (sp.Rational(a_odd, 2)), zeta ** (-sp.Rational(a_odd, 2)))
        F = Z * Lz
        dF_inv = sp.simplify(F.diff(zeta) * F.inv())
        expected_dF = sp.Matrix([[sp.Rational(a_odd, 2) / zeta, (I / pi) * zeta ** (a_odd - 1)],
                                 [0, -sp.Rational(a_odd, 2) / zeta]])
        mat_zero(dF_inv - expected_dF, f"Odd alpha={a_odd} log-derivative at 0")

    b = sp.symbols("b")
    Mb = sp.Matrix([[1, b], [0, 1]]) * J2 * J3 * J4
    mat_zero(Mb - sp.Matrix([[exp(-I * pi * alpha), b * exp(I * pi * alpha) - 1],
                             [0, exp(I * pi * alpha)]]), "Generalized M(b)")
    for a_int in (0, 1, 2):
        M0 = Mb.subs({b: 0, alpha: a_int})
        sgn = (-1) ** a_int
        mat_zero(M0 - sp.Matrix([[sgn, -1], [0, sgn]]), f"M(b=0, alpha={a_int})")
        kappa = (-1) ** (a_int + 1) * I / (2 * pi)
        L0_p = sp.Matrix([[1, kappa * logz], [0, 1]])
        L0_m = sp.Matrix([[1, kappa * (logz + 2 * I * pi)], [0, 1]])
        J2_0, J3_0, J4_0 = [Jk.subs(alpha, a_int) for Jk in (J2, J3, J4)]
        mat_zero((sgn * L0_m * J2_0 * J3_0) - L0_p * J4_0.inv(), f"b=0 alpha={a_int} jump Sigma_3")

    M_pref = (1 / sp.sqrt(2)) * sp.Matrix([[1, I], [I, 1]])
    mat_zero(M_pref * M_pref.inv() - sp.eye(2), "M_pref inverse")
    mat_zero(M_pref.inv() * (I * s3) * M_pref - J3, "P0_-^{-1} P0_+ = J3 on Sigma_3")
    mat_zero(M_pref * s3 * M_pref.inv() - sp.Matrix([[0, -I], [I, 0]]), "M s3 M^{-1}")

    r = sp.symbols("r", positive=True)
    s = sp.symbols("s", real=True)
    th1 = sp.Rational(2, 3) * r ** sp.Rational(3, 2) + s * r ** sp.Rational(1, 2)
    th2 = sp.Rational(2, 3) * (r * exp(2 * I * pi / 3)) ** sp.Rational(3, 2) + s * (r * exp(2 * I * pi / 3)) ** sp.Rational(1, 2)
    th4 = sp.Rational(2, 3) * (r * exp(-2 * I * pi / 3)) ** sp.Rational(3, 2) + s * (r * exp(-2 * I * pi / 3)) ** sp.Rational(1, 2)
    th3_p = sp.Rational(2, 3) * r ** sp.Rational(3, 2) * exp(-3 * I * pi / 2) + s * r ** sp.Rational(1, 2) * exp(-I * pi / 2)
    th3_m = sp.Rational(2, 3) * r ** sp.Rational(3, 2) * exp(3 * I * pi / 2) + s * r ** sp.Rational(1, 2) * exp(I * pi / 2)
    expr_zero(sp.re(th1) - (sp.Rational(2, 3) * r ** sp.Rational(3, 2) + s * r ** sp.Rational(1, 2)), "Re(theta) on Sigma_1")
    expr_zero(sp.re(th2) - (-sp.Rational(2, 3) * r ** sp.Rational(3, 2) + sp.Rational(1, 2) * s * r ** sp.Rational(1, 2)), "Re(theta) on Sigma_2")
    expr_zero(sp.re(th4) - (-sp.Rational(2, 3) * r ** sp.Rational(3, 2) + sp.Rational(1, 2) * s * r ** sp.Rational(1, 2)), "Re(theta) on Sigma_4")
    expr_zero(th3_p + th3_m, "theta_+ + theta_- = 0 on Sigma_3")

    # Gluing checks (Section 7.5): E_-^{-1} E_+ = I and jump conjugation X_-^{-1} J_3 X_+ = J_S
    absx = sp.symbols("absx", positive=True)
    zp_a = absx ** alpha * exp(-I * pi * alpha)
    zm_a = absx ** alpha * exp(I * pi * alpha)
    zp_ha = absx ** (alpha / 2) * exp(-I * pi * alpha / 2)
    zm_ha = absx ** (alpha / 2) * exp(I * pi * alpha / 2)
    expr_zero(exp(I * pi * alpha) * zm_a ** (-1) - absx ** (-alpha), "e^{i pi a} z_-^{-a} = |x|^{-a}")
    expr_zero(exp(-I * pi * alpha) * zp_a ** (-1) - absx ** (-alpha), "e^{-i pi a} z_+^{-a} = |x|^{-a}")
    JS_cut = sp.Matrix([[0, -(absx ** alpha)], [absx ** (-alpha), 0]])
    mat_zero(sp.diag(zm_ha ** (-1), zm_ha) * JS_cut * sp.diag(zp_ha, zp_ha ** (-1)) - J3, "E prefactor J3")
    mat_zero(sp.diag(exp(-I * pi / 4), exp(I * pi / 4)) * (I * s3) * sp.diag(exp(-I * pi / 4), exp(I * pi / 4)) - sp.eye(2), "E_-^{-1} E_+ = I")

    print("[PASS] 1-2. Monodromy, local connection matrices, Schwarz, b=0 variant, gluing & phase checks.")


def check_lax_and_ode() -> None:
    I = sp.I
    s, z, alpha = sp.symbols("s z alpha")
    p = sp.Function("p")(s)
    q = sp.Function("q")(s)
    r_ent = sp.Function("r")(s)
    a = sp.Function("a")(s)
    u = sp.Function("u")(s)
    c = sp.Function("c")(s)
    q11, q12, q21, q22 = sp.symbols("q11 q12 q21 q22")

    s3 = sp.Matrix([[1, 0], [0, -1]])
    M_pref = (1 / sp.sqrt(2)) * sp.Matrix([[1, I], [I, 1]])
    P0 = sp.diag(z ** (-sp.Rational(1, 4)), z ** sp.Rational(1, 4)) * M_pref
    theta = sp.Rational(2, 3) * z ** sp.Rational(3, 2) + s * z ** sp.Rational(1, 2)

    A_inf = sp.simplify(P0.diff(z) * P0.inv() - theta.diff(z) * P0 * s3 * P0.inv())
    B_inf = sp.simplify(P0.diff(s) * P0.inv() - theta.diff(s) * P0 * s3 * P0.inv())
    mat_zero(A_inf - sp.Matrix([[-1 / (4 * z), I + I * s / (2 * z)],
                                [-I * z - I * s / 2, 1 / (4 * z)]]), "A_inf")
    mat_zero(B_inf - sp.Matrix([[0, I], [-I * z, 0]]), "B_inf")

    Psi1 = sp.Matrix([[p, I * q], [r_ent, -p]])
    Psi2 = sp.Matrix([[q11, q12], [q21, q22]])
    invz = sp.symbols("invz")

    def expand_in_invz(mat_expr: sp.Matrix, max_pow: int) -> dict[int, sp.Matrix]:
        sub = mat_expr.subs(z, 1 / invz)
        coeffs: dict[int, sp.Matrix] = {k: sp.zeros(2, 2) for k in range(1, -max_pow - 1, -1)}
        for i in range(2):
            for j in range(2):
                ser = sp.series(sub[i, j], invz, 0, max_pow + 1).removeO().expand()
                for k in range(1, -max_pow - 1, -1):
                    coeffs[k][i, j] = sp.simplify(ser.coeff(invz, -k))
        return coeffs

    G = sp.eye(2) + Psi1 * invz + Psi2 * invz**2
    Ginv = sp.eye(2) - Psi1 * invz + (Psi1 * Psi1 - Psi2) * invz**2
    dG_dz = -Psi1 * invz**2 - 2 * Psi2 * invz**3
    dG_ds = Psi1.diff(s) * invz

    A_inf_inv = A_inf.subs(z, 1 / invz)
    B_inf_inv = B_inf.subs(z, 1 / invz)
    A_ser = (dG_dz * Ginv + G * A_inf_inv * Ginv).subs(invz, 1 / z)
    B_ser = (dG_ds * Ginv + G * B_inf_inv * Ginv).subs(invz, 1 / z)

    A_c = expand_in_invz(A_ser, 1)
    B_c = expand_in_invz(B_ser, 0)

    A1_exp = sp.Matrix([[0, 0], [-I, 0]])
    A0_exp = sp.Matrix([[q, I], [2 * I * p - I * s / 2, -q]])
    B0_exp = sp.Matrix([[q, I], [2 * I * p, -q]])
    mat_zero(A_c[1] - A1_exp, "Large-zeta A_1")
    mat_zero(A_c[0] - A0_exp, "Large-zeta A_0")
    mat_zero(B_c[1] - A1_exp, "Large-zeta B_1")
    mat_zero(B_c[0] - B0_exp, "Large-zeta B_0")
    expr_zero(A_c[-1][0, 1] - (I * s / 2 + 2 * I * p - I * q**2), "Large-zeta (A_{-1})_{12}")

    Am1 = sp.Matrix([[a, -I * u], [c, -a]])
    A = A1_exp * z + A0_exp + Am1 / z
    B = A1_exp * z + B0_exp

    expr_zero(A.trace(), "Tr(A) != 0")
    expr_zero(B.trace(), "Tr(B) != 0")
    expr_zero(Am1.trace(), "Tr(A_{-1}) != 0")
    expr_zero(Am1.det() - (-a**2 + I * u * c), "det(A_{-1})")

    F = A.diff(s) - B.diff(z) + A * B - B * A
    zF = sp.Matrix([[sp.expand(z * F[i, j]) for j in range(2)] for i in range(2)])
    Fc = {k: sp.Matrix([[sp.simplify(zF[i, j].coeff(z, k + 1)) for j in range(2)] for i in range(2)])
          for k in (2, 1, 0, -1)}
    for i in range(2):
        for j in range(2):
            rebuilt = sum(Fc[k][i, j] * z ** (k + 1) for k in (2, 1, 0, -1))
            expr_zero(zF[i, j] - rebuilt, f"Laurent decomposition of F[{i},{j}]")

    mat_zero(Fc[2], "F coeff of z^2")
    mat_zero(Fc[1], "F coeff of z^1")
    mat_zero(Fc[0] - sp.Matrix([[q.diff(s) - u - s / 2, 0],
                                [2 * I * p.diff(s) + 2 * I * a + I / 2 - I * s * q,
                                 -(q.diff(s) - u - s / 2)]]), "F coeff of z^0")
    mat_zero(Fc[-1] - sp.Matrix([[a.diff(s) + 2 * p * u - I * c,
                                  I * (-u.diff(s) + 2 * a + 2 * q * u)],
                                 [c.diff(s) + 2 * c * q - 4 * I * a * p,
                                  -(a.diff(s) + 2 * p * u - I * c)]]), "F coeff of z^{-1}")

    q_rule = {q.diff(s): u + s / 2, q.diff(s, 2): u.diff(s) + sp.Rational(1, 2)}
    p_expr = (q**2 - (u + s / 2)) / 2
    a_expr = u.diff(s) / 2 - q * u
    a_diff = sp.simplify(a_expr.diff(s).subs(q_rule))
    c_expr = -I * (a_diff + 2 * p_expr * u)
    det_expr = sp.simplify(-a_expr**2 + I * u * c_expr)
    p34_lhs = u.diff(s, 2) - ((u.diff(s))**2 - alpha**2) / (2 * u) - 4 * u**2 - 2 * s * u
    expr_zero(det_expr + alpha**2 / 4 - (u / 2) * p34_lhs, "det(A_{-1}) = -alpha^2/4 <=> P_XXXIV")

    p34_sub = {
        u.diff(s, 2): ((u.diff(s))**2 - alpha**2) / (2 * u) + 4 * u**2 + 2 * s * u,
        q.diff(s): u + s / 2,
    }
    p34_sub[u.diff(s, 3)] = sp.simplify(p34_sub[u.diff(s, 2)].diff(s).subs(p34_sub))
    aux_sub = {p: p_expr, a: a_expr, c: c_expr}
    for k in (0, -1):
        Fk = Fc[k].subs(aux_sub).doit()
        Fk = Fk.subs(p34_sub).subs(q.diff(s), u + s / 2).subs(p34_sub)
        mat_zero(Fk, f"Converse F coeff of z^{k} modulo P_XXXIV")
    det_check = sp.simplify(Am1.det().subs(aux_sub).doit().subs(p34_sub))
    expr_zero(det_check + alpha**2 / 4, "Converse det(A_{-1}) modulo P_XXXIV")

    print("[PASS] 3-4. Lax pair, large-zeta expansion, and exact zero-curvature <=> P_XXXIV checks.")


def check_miura_and_special() -> None:
    I = sp.I
    s, x, alpha = sp.symbols("s x alpha")
    r = sp.symbols("r", positive=True)

    y = sp.Function("y")(x)
    for eps in (1, -1):
        aII = sp.Rational(1, 2) - eps * alpha
        pii_rule = {y.diff(x, 2): x * y + 2 * y**3 - aII}
        pii_rule[y.diff(x, 3)] = sp.simplify(pii_rule[y.diff(x, 2)].diff(x).subs(pii_rule))

        v = y.diff(x) + y**2 + x / 2
        u_s = v / r
        up_s = (-r * v.diff(x)) / r
        upp_s = (r**2 * v.diff(x, 2)) / r

        res = (2 * u_s * upp_s - up_s**2 - 8 * u_s**3 - 4 * s * u_s**2 + alpha**2)
        res = res.subs(s, -x / r).subs(pii_rule)
        expr_zero(reduce_r3(res, r), f"Forward Miura (eps={eps})")

        u = sp.Function("u")(s)
        p34_rule = {u.diff(s, 2): ((u.diff(s))**2 - alpha**2) / (2 * u) + 4 * u**2 + 2 * s * u}
        p34_rule[u.diff(s, 3)] = sp.simplify(p34_rule[u.diff(s, 2)].diff(s).subs(p34_rule))

        w = (u.diff(s) + eps * alpha) / (2 * u)
        expr_zero(sp.simplify((w.diff(s) + w**2 - (2 * u + s)).subs(p34_rule)),
                  f"Inverse Miura recovery (eps={eps})")

        y_x = -w / r
        ypp_x = -w.diff(s, 2) / r**3
        pii_res = ypp_x - (x * y_x + 2 * y_x**3 - aII)
        pii_res = pii_res.subs(x, -r * s).subs(p34_rule)
        expr_zero(reduce_r3(pii_res, r), f"Inverse Miura P_II residual (eps={eps})")
        # Confirm DLMF (32.2.2) sign: w'' = 2 w^3 + x w + a_DLMF with a_DLMF = -aII
        a_dlmf = -aII
        expr_zero(reduce_r3((ypp_x - (x * y_x + 2 * y_x**3 + a_dlmf)).subs(x, -r * s).subs(p34_rule), r),
                  f"DLMF (32.2.2) sign (eps={eps})")

    t = sp.symbols("t")
    u_fn = sp.Function("u")
    p34_t = u_fn(t).diff(t, 2) - ((u_fn(t).diff(t))**2 - alpha**2) / (2 * u_fn(t)) - 4 * u_fn(t)**2 - 2 * t * u_fn(t)
    u_tilde = u_fn(-s)
    p34_iko = u_tilde.diff(s, 2) - ((u_tilde.diff(s))**2 - alpha**2) / (2 * u_tilde) - 4 * u_tilde**2 + 2 * s * u_tilde
    expr_zero(p34_iko - p34_t.subs(t, -s), "IKO2008 sign flip u_tilde(s) = u(-s)")

    for a_half in (sp.Rational(1, 2), -sp.Rational(1, 2)):
        u_sol = -s / 2
        res_h = u_sol.diff(s, 2) - (u_sol.diff(s)**2 - a_half**2) / (2 * u_sol) - 4 * u_sol**2 - 2 * s * u_sol
        expr_zero(res_h, f"Special solution u=-s/2 at alpha={a_half}")

    phi = sp.Function("phi")(s)
    airy_rule = {phi.diff(s, 2): s * phi}
    airy_rule[phi.diff(s, 3)] = sp.simplify(airy_rule[phi.diff(s, 2)].diff(s).subs(airy_rule))
    airy_rule[phi.diff(s, 4)] = sp.simplify(airy_rule[phi.diff(s, 3)].diff(s).subs(airy_rule))
    u_ai = (phi.diff(s) / phi)**2 - s
    for a_one in (1, -1):
        res_1 = 2 * u_ai * u_ai.diff(s, 2) - u_ai.diff(s)**2 - 8 * u_ai**3 - 4 * s * u_ai**2 + a_one**2
        expr_zero(res_1.subs(airy_rule), f"Airy special solution at alpha={a_one}")

    z = sp.symbols("z")
    G0 = sp.Matrix([[1, 0], [I * s**2 / 4, 1]])
    A_ai = sp.simplify(G0 * sp.Matrix([[0, I], [-I * (z + s), 0]]) * G0.inv())
    B_ai = sp.simplify(G0.diff(s) * G0.inv() + G0 * sp.Matrix([[0, I], [-I * (z + s), 0]]) * G0.inv())
    q_ai = s**2 / 4
    p_ai = s * (s**3 - 8) / 32
    A_lax0 = sp.Matrix([[0, 0], [-I, 0]]) * z + sp.Matrix([[q_ai, I], [2 * I * p_ai - I * s / 2, -q_ai]])
    B_lax0 = sp.Matrix([[0, 0], [-I, 0]]) * z + sp.Matrix([[q_ai, I], [2 * I * p_ai, -q_ai]])
    mat_zero(A_ai - A_lax0, "alpha=0 Airy A matrix match")
    mat_zero(B_ai - B_lax0, "alpha=0 Airy B matrix match")
    mat_zero(A_ai.diff(s) - B_ai.diff(z) + A_ai * B_ai - B_ai * A_ai, "alpha=0 Airy zero-curvature")

    w, iw = sp.symbols("w iw")
    s3 = sp.Matrix([[1, 0], [0, -1]])
    M_pref = (1 / sp.sqrt(2)) * sp.Matrix([[1, I], [I, 1]])
    P0w = sp.diag(w ** (-sp.Rational(1, 4)), w ** sp.Rational(1, 4)) * M_pref
    A_ai_inf = sp.simplify(P0w.diff(w) * P0w.inv() - w ** sp.Rational(1, 2) * P0w * s3 * P0w.inv())
    P1a = sp.Matrix([[0, 0], [sp.Rational(7, 48) * I, 0]])
    P2a = sp.Matrix([[0, sp.Rational(5, 48) * I], [0, 0]])
    P3a = sp.diag(sp.Rational(385, 4608), -sp.Rational(455, 4608))
    Ga = sp.eye(2) + P1a * iw + P2a * iw**2 + P3a * iw**3
    Ga_inv = (sp.eye(2) - P1a * iw + (P1a**2 - P2a) * iw**2
              + (-P1a**3 + P1a * P2a + P2a * P1a - P3a) * iw**3)
    dGa = -P1a * iw**2 - 2 * P2a * iw**3 - 3 * P3a * iw**4
    res_ai = dGa * Ga_inv + Ga * A_ai_inf.subs(w, 1 / iw) * Ga_inv - sp.Matrix([[0, I], [-I / iw, 0]])
    for i in range(2):
        for j in range(2):
            ser = sp.series(res_ai[i, j], iw, 0, 3).removeO()
            expr_zero(ser, f"Airy ODE residual through O(w^-2) at ({i},{j})")

    print("[PASS] 5-6. Miura <-> P_II, IKO2008 flip, alpha=+-1/2, alpha=+-1, and alpha=0 Airy checks.")


def check_numerical_mpmath() -> None:
    import mpmath as mp
    mp.mp.dps = 45
    omega = mp.exp(2j * mp.pi / 3)
    omega2 = omega**2

    def psi_ai_sector(k: int, w: mp.mpc) -> mp.matrix:
        y0 = mp.airyai(w)
        y1 = omega * mp.airyai(omega * w)
        y2 = omega2 * mp.airyai(omega2 * w)
        dy0 = mp.airyai(w, derivative=1)
        dy1 = omega2 * mp.airyai(omega * w, derivative=1)
        dy2 = omega * mp.airyai(omega2 * w, derivative=1)
        rt = mp.sqrt(2 * mp.pi)
        if k == 1:
            return rt * mp.matrix([[y0, -y2], [-1j * dy0, 1j * dy2]])
        if k == 2:
            return rt * mp.matrix([[-y1, -y2], [1j * dy1, 1j * dy2]])
        if k == 3:
            return rt * mp.matrix([[-y2, y1], [1j * dy2, -1j * dy1]])
        return rt * mp.matrix([[y0, y1], [-1j * dy0, -1j * dy1]])

    s_val = mp.mpf("1.3")
    G0 = mp.matrix([[1, 0], [1j * s_val**2 / 4, 1]])
    J1 = mp.matrix([[1, 1], [0, 1]])
    J2 = mp.matrix([[1, 0], [-1, 1]])
    J3 = mp.matrix([[0, -1], [1, 0]])
    J4 = mp.matrix([[1, 0], [-1, 1]])
    # Shifted-vertex Airy reduction satisfies exact outward jumps on Sigma_1..Sigma_4 at alpha=0
    pts = [
        (1, 4, 1, mp.mpf("0.7"), J1),      # Sigma_1: + is Omega_1, - is Omega_4
        (2, 1, 2, mp.mpf("0.7") * mp.exp(2j * mp.pi / 3), J2),
        (3, 2, 3, mp.mpf("-0.7"), J3),
        (4, 3, 4, mp.mpf("0.7") * mp.exp(-2j * mp.pi / 3), J4),
    ]
    # Shifted-vertex Airy reduction satisfies exact outward jumps on Sigma_1..Sigma_4 at alpha=0
    # Wait: verify the explicit jump matrices on Sigma_1..Sigma_4 match J1..J4
    max_j = mp.mpf(0)
    for _idx, km, kp, zpt, Jk in pts:
        Pm = G0 * psi_ai_sector(km, zpt + s_val)
        Pp = G0 * psi_ai_sector(kp, zpt + s_val)
        err = max(abs((Pp - Pm * Jk)[i, j]) for i in range(2) for j in range(2))
        if err > max_j:
            max_j = err
    assert max_j < mp.mpf("1e-40"), f"Shifted-vertex Airy jump error: {max_j}"

    # Verify Psi_1(s) at alpha=0 numerically using closed-form inverse at large zeta
    zbig = mp.mpf("1000") * mp.exp(1j * mp.pi / 4)
    M_p = (1 / mp.sqrt(2)) * mp.matrix([[1, 1j], [1j, 1]])
    M_p_inv = (1 / mp.sqrt(2)) * mp.matrix([[1, -1j], [-1j, 1]])
    th = mp.mpf(2) / 3 * zbig ** mp.mpf("1.5") + s_val * mp.sqrt(zbig)
    P_asy = zbig ** mp.mpf("-0.25")
    D_z_inv = mp.matrix([[mp.exp(th), 0], [0, mp.exp(-th)]]) * M_p_inv * mp.matrix([[1 / P_asy, 0], [0, P_asy]])
    Psi_num = G0 * psi_ai_sector(1, zbig + s_val)
    Psi1_num = zbig * (Psi_num * D_z_inv - mp.eye(2))
    Psi1_exp = mp.matrix([
        [s_val * (s_val**3 - 8) / 32, 1j * s_val**2 / 4],
        [mp.mpf(7) / 48 * 1j + 1j * s_val**3 * (s_val**3 - 16) / 192, -s_val * (s_val**3 - 8) / 32],
    ])
    err_psi1 = max(abs((Psi1_num - Psi1_exp)[i, j]) for i in range(2) for j in range(2))
    assert err_psi1 < mp.mpf("1e-2"), f"Psi1(s) alpha=0 numerical check failed: {err_psi1}"

    # Verify alpha=1 Airy-ratio solution u(s) = (Ai'/Ai)^2 - s numerically satisfies P_XXXIV
    sv = mp.mpf("2.5")
    ai = mp.airyai(sv)
    aip = mp.airyai(sv, derivative=1)
    r = aip / ai
    u = r**2 - sv
    up = -2 * r * u - 1
    upp = 6 * u**2 + 4 * sv * u + 2 * r
    res_p34 = abs(upp - ((up**2 - 1) / (2 * u) + 4 * u**2 + 2 * sv * u))
    assert res_p34 < mp.mpf("1e-42"), f"alpha=1 Airy-ratio P_XXXIV err: {res_p34}"

    # Verify sign of u(s) = -2^(-1/3)*(y' + y^2 + x/2) as s -> +inf (x -> -inf) for -y_HM vs +y_HM
    # Leading asymptotics of +y_HM(x) as x -> -inf: sqrt(-x/2) - (1/(8*sqrt(2)))*(-x)^(-5/2)
    s_lg = mp.mpf("50")
    x_lg = -(mp.mpf(2) ** (mp.mpf(1) / 3)) * s_lg
    y_hm = mp.sqrt(-x_lg / 2)
    yp_hm = -1 / (2 * mp.sqrt(2 * (-x_lg)))
    u_plus_hm = (mp.mpf(2) ** (-mp.mpf(1) / 3)) * (yp_hm + y_hm**2 + x_lg / 2)
    u_minus_hm = (mp.mpf(2) ** (-mp.mpf(1) / 3)) * (-yp_hm + (-y_hm)**2 + x_lg / 2)
    assert abs(u_plus_hm + 1 / (4 * mp.sqrt(s_lg))) < mp.mpf("1e-40")
    assert abs(u_minus_hm - 1 / (4 * mp.sqrt(s_lg))) < mp.mpf("1e-40")

    print(f"[PASS] 7. mpmath (dps=45): shifted-vertex Airy jump={mp.nstr(max_j, 3)}, "
          f"Psi1 err={mp.nstr(err_psi1, 3)}, alpha=1 err={mp.nstr(res_p34, 3)}, -y_HM sign verified.")


def main() -> int:
    check_monodromy_and_local()
    check_lax_and_ode()
    check_miura_and_special()
    check_numerical_mpmath()
    print("ALL CHECKS PASSED (Chapter 7: Painleve XXXIV Parametrix).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
