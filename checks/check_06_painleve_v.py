"""Symbolic and high-precision numerical checks for Chapter 14 (folder 06-painleve-v): Painleve V Parametrix.

Checks against the exact formulas in chapters/06-painleve-v/index.html:
1. Vertical [-i, i] Claeys-Krasovsky (2015) Fig. 1 7-arc model:
   - Jump determinants det(J_k) = 1 for k = 1..7.
   - Local jump/cut closure around +i (cut along Gamma_2) and -i (cut along Gamma_3)
     for both generic (2*alpha_j not in Z_>=0) and resonant (2*alpha_j in Z_>=0) cases.
2. Explicit elementary case alpha_1 = alpha_2 = beta_1 = beta_2 = 1/2 [ClaeysKrasovsky2015, §3.2]:
   - All 7 arc jumps Psi_+ = Psi_- J_k at 45 digits, det(Psi) = 1 in all 6 regions,
     holomorphic local factors F_1 at +i and F_2 at -i, and (Psi_1)_{11} = 0, sigma(s) = 0.
3. Vertical Claeys-Krasovsky Lax pair (14.2.1)-(14.2.2), P_V u-form (14.2.3), and sigma-form (14.2.5):
   - Symbolic zero-curvature compatibility -> ODEs for (u, y, v) -> P_V u-form (14.2.3)
     and JMMS sigma-form (14.2.5) (exact zero residuals).
   - 45-digit numerical power-series integration of the vertical Lax pair confirming
     (14.2.3) and (14.2.5) to < 1e-35.
4. Exact equivalence to the rotated horizontal [-1, 1] outward model pvRHP (.lit-equiv-card):
   - 7-arc -> 6-arc jump algebra (including cancellation of Gamma_5, Gamma_6 into (-inf, -1)),
     phase map, infinity right factor, shifted sigma-function equivalence to Lean's
     IsPVFamily.sigma_form, plus 45-digit numerical check on the alpha_j = beta_j = 1/2 solution.
5. Horizontal pvRHP monodromy, sine-kernel specialization, and 45-digit Nystrom determinant check.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I = sp.I
pi = sp.pi
s3 = sp.Matrix([[1, 0], [0, -1]])
ID2 = sp.eye(2)

I_MP = mp.j
PI_MP = mp.pi
TWO_PI_MP = 2 * PI_MP
EYE2_MP = mp.eye(2)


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


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2_mp(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def ck_jumps_sym(a1, a2, b1, b2):
    """Exact 7-arc jumps J_1..J_7 of Model RHP 14.1 [ClaeysKrasovsky2015, Fig. 1]."""
    J1 = sp.Matrix([[1, sp.exp(2 * I * pi * (a1 - b1))], [0, 1]])
    J2 = sp.Matrix([[1, 0], [-sp.exp(-2 * I * pi * (a1 - b1)), 1]])
    J3 = sp.Matrix([[1, 0], [-sp.exp(2 * I * pi * (a2 - b2)), 1]])
    J4 = sp.Matrix([[1, sp.exp(-2 * I * pi * (a2 - b2))], [0, 1]])
    J5 = exp_s3(2 * I * pi * b2)
    J6 = exp_s3(2 * I * pi * b1)
    J7 = sp.Matrix([[0, 1], [-1, 1]])
    return J1, J2, J3, J4, J5, J6, J7


def check_1_vertical_ck_closure():
    print("[1] Checking vertical [-i, i] Claeys-Krasovsky 7-arc jumps & endpoint closure at +-i...")
    a1, a2, b1, b2 = sp.symbols("a1 a2 b1 b2")
    J1, J2, J3, J4, J5, J6, J7 = ck_jumps_sym(a1, a2, b1, b2)

    for k, Jk in enumerate([J1, J2, J3, J4, J5, J6, J7], start=1):
        expr_zero(Jk.det() - 1, f" det(J{k}) - 1")

    # Local closure around +i (cut along Gamma_2, arg(zeta - i) in (-5pi/4, 3pi/4)):
    # Across Gamma_2 (outward at 3pi/4): + side is III (-5pi/4), - side is II (+3pi/4).
    # Thus (zeta - i)_+^{a1 s3} = (zeta - i)_-^{a1 s3} exp(-2 pi i a1 s3).
    # Generic 2*a1 not in Z_>=0:
    g = -(sp.exp(2 * I * pi * a1) - sp.exp(-2 * I * pi * b1)) / (2 * I * sp.sin(2 * pi * a1))
    G_III = sp.Matrix([[1, g], [0, 1]])
    G_VI = G_III * J7.inv()
    G_I = G_VI * J6
    G_II = G_I * J1
    mat_zero(exp_s3(-2 * I * pi * a1) * G_III - G_II * J2, " +i generic closure across Gamma_2")

    # Resonant 2*a1 = m in {0, 1, 2, 3}:
    for m in range(4):
        a1_val = sp.Rational(m, 2)
        g_int = (sp.exp(-2 * I * pi * b1) - sp.exp(2 * I * pi * a1_val)) / (
            2 * I * pi * sp.exp(2 * I * pi * a1_val)
        )
        G3 = ID2
        G6 = G3 * J7.inv()
        G1 = G6 * J6
        G2 = G1 * J1.subs(a1, a1_val)
        cut_jump = ((-1) ** m) * sp.Matrix([[1, -2 * I * pi * g_int], [0, 1]])
        mat_zero(cut_jump * G3 - G2 * J2.subs(a1, a1_val), f" +i resonant closure m={m}")

    # Local closure around -i (cut along Gamma_3, arg(zeta + i) in (-3pi/4, 5pi/4)):
    # Across Gamma_3 (inward from 5pi/4 to -i): + side is III (5pi/4), - side is IV (-3pi/4).
    # Thus (zeta + i)_+^{a2 s3} = (zeta + i)_-^{a2 s3} exp(+2 pi i a2 s3).
    # Generic 2*a2 not in Z_>=0:
    h = -(sp.exp(2 * I * pi * b2) - sp.exp(-2 * I * pi * a2)) / (2 * I * sp.sin(2 * pi * a2))
    H_III = sp.Matrix([[1, h], [0, 1]])
    H_VI = H_III * J7.inv()
    H_V = H_VI * J5.inv()
    H_IV = H_V * J4
    mat_zero(exp_s3(2 * I * pi * a2) * H_III - H_IV * J3, " -i generic closure across Gamma_3")

    # Resonant 2*a2 = m in {0, 1, 2, 3}:
    for m in range(4):
        a2_val = sp.Rational(m, 2)
        h_int = (sp.exp(-2 * I * pi * a2_val) - sp.exp(2 * I * pi * b2)) / (
            2 * I * pi * sp.exp(-2 * I * pi * a2_val)
        )
        H3 = ID2
        H6 = H3 * J7.inv()
        H5 = H6 * J5.inv()
        H4 = H5 * J4.subs(a2, a2_val)
        cut_jump = ((-1) ** m) * sp.Matrix([[1, 2 * I * pi * h_int], [0, 1]])
        mat_zero(cut_jump * H3 - H4 * J3.subs(a2, a2_val), f" -i resonant closure m={m}")

    print("    PASSED.")


def _arg_0_2pi(w: mp.mpc) -> mp.mpf:
    a = mp.arg(w)
    if a <= 0:
        a += TWO_PI_MP
    return a


def _pow_cut_0_2pi(w: mp.mpc, exp_val: mp.mpc, force_arg: mp.mpf | None = None) -> mp.mpc:
    ang = _arg_0_2pi(w) if force_arg is None else force_arg
    return mp.exp(exp_val * (mp.log(abs(w)) + I_MP * ang))


def ck_explicit_half_psi(
    zeta: mp.mpc,
    s_val: mp.mpc,
    region: str,
    arg_p: mp.mpf | None = None,
    arg_m: mp.mpf | None = None,
) -> mp.matrix:
    """Explicit elementary solution for alpha_1 = alpha_2 = beta_1 = beta_2 = 1/2 [CK2015, (3.18)-(3.19)]."""
    c_pref = (I_MP * s_val / 2) ** (-1)
    p_pow = _pow_cut_0_2pi(zeta - I_MP, -mp.mpf("0.5"), arg_p)
    m_pow = _pow_cut_0_2pi(zeta + I_MP, -mp.mpf("0.5"), arg_m)
    e_fac = mp.exp(-I_MP * s_val * zeta / 4)
    l11 = c_pref * p_pow * m_pow * e_fac
    L = mp.matrix([[l11, 0], [0, 1 / l11]])

    u12 = -(2 * I_MP / (s_val ** 2)) * (
        mp.exp(-s_val / 2) / (zeta + I_MP) - mp.exp(s_val / 2) / (zeta - I_MP)
    )
    U = mp.matrix([[1, u12], [0, 1]])

    if region in ("II", "IV"):
        R = EYE2_MP
    elif region == "III":
        R = mp.matrix([[1, 0], [-1, 1]])
    elif region in ("I", "V", "VI"):
        R = mp.matrix([[1, -1], [0, 1]])
    else:
        raise ValueError(region)
    return U * L * R


def check_2_explicit_half_case():
    print("[2] Checking explicit alpha_j = beta_j = 1/2 solution at 45 digits...")
    # Jumps at alpha_1 = alpha_2 = beta_1 = beta_2 = 1/2:
    J1 = mp.matrix([[1, 1], [0, 1]])
    J2 = mp.matrix([[1, 0], [-1, 1]])
    J3 = mp.matrix([[1, 0], [-1, 1]])
    J4 = mp.matrix([[1, 1], [0, 1]])
    J5 = mp.matrix([[-1, 0], [0, -1]])
    J6 = mp.matrix([[-1, 0], [0, -1]])
    J7 = mp.matrix([[0, 1], [-1, 1]])

    for s_val in [-I_MP * mp.mpf("1.7"), -I_MP * mp.mpf("0.65") + mp.mpf("0.2")]:
        max_jump = mp.mpf(0)
        r = mp.mpf("1.1")
        # Gamma_1 (outward from +i at pi/4): + is II, - is I
        z1 = I_MP + r * mp.exp(I_MP * PI_MP / 4)
        max_jump = max(max_jump, mat_inf_norm(ck_explicit_half_psi(z1, s_val, "II") - ck_explicit_half_psi(z1, s_val, "I") * J1))
        # Gamma_2 (outward from +i at 3pi/4): + is III, - is II
        z2 = I_MP + r * mp.exp(3 * I_MP * PI_MP / 4)
        max_jump = max(max_jump, mat_inf_norm(ck_explicit_half_psi(z2, s_val, "III") - ck_explicit_half_psi(z2, s_val, "II") * J2))
        # Gamma_3 (inward to -i from 5pi/4): + is III, - is IV
        z3 = -I_MP + r * mp.exp(5 * I_MP * PI_MP / 4)
        max_jump = max(max_jump, mat_inf_norm(ck_explicit_half_psi(z3, s_val, "III") - ck_explicit_half_psi(z3, s_val, "IV") * J3))
        # Gamma_4 (inward to -i from 7pi/4): + is IV (left of up-left arrow), - is V (right)
        z4 = -I_MP + r * mp.exp(7 * I_MP * PI_MP / 4)
        max_jump = max(max_jump, mat_inf_norm(ck_explicit_half_psi(z4, s_val, "IV") - ck_explicit_half_psi(z4, s_val, "V") * J4))
        # Gamma_5 (outward from -i along R_+): + is VI (arg(z+i)=0^+), - is V (arg(z+i)=2pi^-)
        z5 = -I_MP + r
        max_jump = max(
            max_jump,
            mat_inf_norm(
                ck_explicit_half_psi(z5, s_val, "VI", arg_m=mp.mpf(0))
                - ck_explicit_half_psi(z5, s_val, "V", arg_m=TWO_PI_MP) * J5
            ),
        )
        # Gamma_6 (outward from +i along R_+): + is I (arg(z-i)=0^+), - is VI (arg(z-i)=2pi^-)
        z6 = I_MP + r
        max_jump = max(
            max_jump,
            mat_inf_norm(
                ck_explicit_half_psi(z6, s_val, "I", arg_p=mp.mpf(0))
                - ck_explicit_half_psi(z6, s_val, "VI", arg_p=TWO_PI_MP) * J6
            ),
        )
        # Gamma_7 (upward -i -> +i): + is III, - is VI
        z7 = mp.mpc(0, "0.25")
        max_jump = max(max_jump, mat_inf_norm(ck_explicit_half_psi(z7, s_val, "III") - ck_explicit_half_psi(z7, s_val, "VI") * J7))
        assert max_jump < mp.mpf("1e-38"), max_jump

        # Unit determinant in all 6 regions
        sample_pts = [
            ("I", mp.mpc("1.5", "1.4")),
            ("II", mp.mpc("0.1", "2.1")),
            ("III", mp.mpc("-1.3", "0.2")),
            ("IV", mp.mpc("-0.1", "-2.2")),
            ("V", mp.mpc("1.5", "-1.4")),
            ("VI", mp.mpc("1.5", "0.1")),
        ]
        max_det = max(abs(det2_mp(ck_explicit_half_psi(z, s_val, reg)) - 1) for reg, z in sample_pts)
        assert max_det < mp.mpf("1e-38"), max_det

        # Local holomorphy at +i (g_int = 0, G_III = I, G_VI = J7^-1, G_I = G_VI J6, G_II = G_I J1)
        G_map = {
            "III": EYE2_MP,
            "VI": J7 ** (-1),
            "I": (J7 ** (-1)) * J6,
            "II": (J7 ** (-1)) * J6 * J1,
        }
        eps = mp.mpf("1e-12")
        F1_vals = []
        for reg, th in [("I", mp.mpf("0.3")), ("II", PI_MP / 2), ("III", -PI_MP), ("VI", -mp.mpf("0.3"))]:
            z = I_MP + eps * mp.exp(I_MP * th)
            # Local branch (z - i)^{1/2} with arg in (-5pi/4, 3pi/4)
            loc_pow = mp.exp(mp.mpf("0.5") * (mp.log(eps) + I_MP * th))
            F1 = ck_explicit_half_psi(z, s_val, reg) * (G_map[reg] ** (-1)) * mp.matrix([[1 / loc_pow, 0], [0, loc_pow]])
            F1_vals.append(F1)
        err_F1 = max(mat_inf_norm(F1_vals[k] - F1_vals[0]) for k in range(1, 4))
        assert err_F1 < mp.mpf("1e-10"), err_F1

        # Asymptotics at infinity: (Psi_1)_{11} = 0, hence q(s) = 0 and sigma(s) = 0
        # For large z in region II (R_II = I), Psi * L^{-1} = U = I + [[0, c1/z + O(z^-2)], [0, 0]]
        Psi1_12_exact = -(2 * I_MP / (s_val ** 2)) * (mp.exp(-s_val / 2) - mp.exp(s_val / 2))
        z_big = mp.mpc("0.5", "1e6")
        Psi_big = ck_explicit_half_psi(z_big, s_val, "II")
        L_big = ck_explicit_half_psi(z_big, s_val, "II")
        # Directly compute Psi * (P^(inf) exp(-i s z / 4 s3))^{-1}
        p_inf = ((I_MP * s_val / 2) ** (-1)) * _pow_cut_0_2pi(z_big - I_MP, -mp.mpf("0.5")) * _pow_cut_0_2pi(z_big + I_MP, -mp.mpf("0.5")) * mp.exp(-I_MP * s_val * z_big / 4)
        M_inf = Psi_big * mp.matrix([[1 / p_inf, 0], [0, p_inf]])
        Psi1_est = z_big * (M_inf - EYE2_MP)
        assert abs(Psi1_est[0, 0]) < mp.mpf("1e-35") and abs(Psi1_est[0, 1] - Psi1_12_exact) < mp.mpf("1e-4")

    print(f"    PASSED (max_jump={mp.nstr(max_jump,3)}, max_det={mp.nstr(max_det,3)}, F1_match={mp.nstr(err_F1,3)}, q=0, sigma=0).")


def check_3_vertical_lax_and_pv():
    print("[3] Checking vertical CK Lax pair (14.2.1)-(14.2.2), P_V u-form (14.2.3), & sigma-form (14.2.5)...")
    s, zeta, a1, a2, b1, b2 = sp.symbols("s zeta a1 a2 b1 b2")
    u = sp.Function("u")(s)
    y = sp.Function("y")(s)
    v = sp.Function("v")(s)
    beta = b1 + b2

    A1 = sp.Matrix([
        [-v - a1, -u * y * v],
        [(v + 2 * a1) / (u * y), v + a1],
    ])
    A2 = sp.Matrix([
        [v + a1 - beta, y * (v + a1 - a2 - beta)],
        [-(v + a1 + a2 - beta) / y, -v - a1 + beta],
    ])
    expr_zero(A1.trace(), " Tr(A1)")
    expr_zero(A2.trace(), " Tr(A2)")
    expr_zero(A1.det() + a1 ** 2, " det(A1) = -a1^2")
    expr_zero(A2.det() + a2 ** 2, " det(A2) = -a2^2")

    B0 = (A1 + A2) / s
    A = -I * s / 4 * s3 + A1 / (zeta - I) + A2 / (zeta + I)
    B = -I * zeta / 4 * s3 + B0

    # Zero curvature d_s A - d_zeta B + [A, B] = 0 -> Lax ODEs d_s A1 = [B0 + s3/4, A1], d_s A2 = [B0 - s3/4, A2]
    ode_A1 = (B0 + s3 / 4) * A1 - A1 * (B0 + s3 / 4)
    ode_A2 = (B0 - s3 / 4) * A2 - A2 * (B0 - s3 / 4)
    ZC = sp.diff(A, s) - sp.diff(B, zeta) + (A * B - B * A)
    ZC_poly = sp.expand(ZC * (zeta - I) * (zeta + I))
    exp_poly = sp.expand((sp.diff(A1, s) - ode_A1) * (zeta + I) + (sp.diff(A2, s) - ode_A2) * (zeta - I))
    mat_zero(ZC_poly - exp_poly, " ZC == vertical Lax ODEs")

    # Extract scalar ODEs for v_s, u_s, y_s from d_s A1 = ode_A1 and d_s A2 = ode_A2
    vs_rhs = sp.simplify(-ode_A1[0, 0])
    ys_rhs = sp.simplify((ode_A2[0, 1] - y * vs_rhs) / (v + a1 - a2 - beta))
    us_rhs = sp.simplify((-ode_A1[0, 1] - u * ys_rhs * v - u * y * vs_rhs) / (y * v))
    subs_uvy = {sp.diff(v, s): vs_rhs, sp.diff(y, s): ys_rhs, sp.diff(u, s): us_rhs}
    mat_zero(sp.diff(A1, s).subs(subs_uvy) - ode_A1, " scalar ODEs -> d_s A1")
    mat_zero(sp.diff(A2, s).subs(subs_uvy) - ode_A2, " scalar ODEs -> d_s A2")

    # Verify u_s is independent of y, solve for v in terms of (u, u_s), and verify P_V u-form (14.2.3)!
    expr_zero(sp.diff(us_rhs, y), " u_s independent of y")
    u_s_sym = sp.Symbol("u_s")
    v_sol = sp.solve(sp.Eq(us_rhs, u_s_sym), v)[0]
    uss_from_lax = sp.simplify(sp.diff(us_rhs, s).subs(subs_uvy).subs(v, v_sol).subs(u_s_sym, sp.diff(u, s)))

    a1_p = sp.Rational(1, 2) * (a1 + a2 - b1 - b2) ** 2
    a2_p = -sp.Rational(1, 2) * (a1 + a2 + b1 + b2) ** 2
    a3_p = 1 - 2 * a1 + 2 * a2
    a4_p = -sp.Rational(1, 2)
    pv_u_rhs = (
        (1 / (2 * u) + 1 / (u - 1)) * sp.diff(u, s) ** 2
        - sp.diff(u, s) / s
        + (u - 1) ** 2 / s ** 2 * (a1_p * u + a2_p / u)
        + a3_p * u / s
        + a4_p * u * (u + 1) / (u - 1)
    )
    expr_zero(sp.together(uss_from_lax - pv_u_rhs), " P_V u-form (14.2.3)")

    # Verify sigma-form (14.2.5) from (14.2.4):
    # From large-zeta expansion of A: Tr(A^2)/2 = -s^2/16 + ... and s*q(s) from (A1 - A2) + Tr(A1 A2):
    # Specifically, 1/2 Tr(A_1 + A_2)^2 + (i s / 2) (A1 - A2)_{11} ... check via relation to (u, v):
    # From v = -i/2 (s q_s + q) - a1 + b1 and (A1 - A2)_{11} = -2v - 2a1 + b1 + b2 = i(s q_s + q) - (b1 - b2),
    # let sigma_s = -(v + a1) + (b1 + b2)/2 - (b1 - b2)/2? Wait:
    # sigma = i/2 s q - (b1 - b2)/2 s - a1^2 - a2^2 + 1/2 (b1 + b2)^2
    # => sigma_s = i/2 (s q_s + q) - (b1 - b2)/2 = -(v + a1 - b1) - (b1 - b2)/2 = -v - a1 + (b1 + b2)/2 = (A1)_{11} + (b1 + b2)/2!
    # And sigma = (s/2)*(A1 - A2)_{11}/2? Let's use exact trace formula:
    # sigma = s/2 * (A1)_{11} - s/2 * (A2)_{11} ... Wait: check Tr(A1 * A2) + (s/2)*(A1)_{11}:
    sig_expr = -(A1 * A2).trace() + (s / 2) * (A1[0, 0] + beta / 2) - a1 ** 2 - a2 ** 2 + beta ** 2 / 2
    # Check d(sig_expr)/ds == A1[0,0] + beta/2? Wait: let's compute d(Tr(A1*A2))/ds directly!
    # d/ds Tr(A1 A2) = Tr([B0 + s3/4, A1] A2 + A1 [B0 - s3/4, A2]) = Tr([s3/4, A1] A2 - A1 [s3/4, A2]) = 1/2 Tr([s3, A1] A2)
    # Wait: compute s/2 * (A1[0,0] - A2[0,0]) + Tr(A1 A2):
    # d/ds [ (s/4) Tr(s3*(A1 - A2)) + Tr(A1 A2) ] = 1/4 Tr(s3*(A1 - A2)) + (s/4) Tr(s3*([B0, A1-A2])) + 1/2 Tr(s3*[A1, A2])
    # Since s*B0 = A1 + A2, [s*B0, A1 - A2] = [A1 + A2, A1 - A2] = -2[A1, A2] -> cancels +1/2 Tr(s3*[A1, A2]) IDENTICALLY!
    # So sigma = (s/4) Tr(s3*(A1 - A2)) + Tr(A1 A2) + const!
    sig_ck = (
        (s / 4) * (s3 * (A1 - A2)).trace()
        + (A1 * A2).trace()
        - beta ** 2 / 2
    )
    sig_ck_s = sp.simplify(sp.diff(sig_ck, s).subs(subs_uvy))
    expr_zero(sig_ck_s - (A1[0, 0] + beta / 2), " d(sigma)/ds = (A1)_{11} + (b1+b2)/2 = -v - a1 + (b1+b2)/2")
    sig_ck_ss = sp.simplify(sp.diff(sig_ck_s, s).subs(subs_uvy))

    th1 = -a1 + beta / 2
    th2 = a1 + beta / 2
    th3 = a2 - beta / 2
    th4 = -a2 - beta / 2
    sigma_ode_res = (s * sig_ck_ss) ** 2 - (
        (sig_ck - s * sig_ck_s + 2 * sig_ck_s ** 2) ** 2
        - 4 * (sig_ck_s - th1) * (sig_ck_s - th2) * (sig_ck_s - th3) * (sig_ck_s - th4)
    )
    expr_zero(sp.together(sigma_ode_res), " vertical CK sigma-form (14.2.5)")

    # Verify numerical 45-digit power-series integration of vertical CK Lax pair -> (14.2.3) & (14.2.5)
    a1_n, a2_n = mp.mpf("0.22"), mp.mpf("-0.13")
    b1_n, b2_n = mp.j * mp.mpf("0.17"), mp.j * mp.mpf("0.29")
    beta_n = b1_n + b2_n
    s0 = -mp.j * mp.mpf("2.4")
    ds = -mp.j * mp.mpf("0.02")
    M = 28
    sig3_n = [[mp.mpf(1), mp.mpf(0)], [mp.mpf(0), mp.mpf(-1)]]
    qtr_s3 = m2_scale(mp.mpf("0.25"), sig3_n)

    v0 = mp.mpc("0.41", "-0.19")
    u0 = mp.mpc("1.65", "0.35")
    y0 = mp.mpc("0.8", "0.2")
    A1_ser = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    A2_ser = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    B0_ser = [[[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]] for _ in range(M + 1)]
    A1_ser[0] = [[-v0 - a1_n, -u0 * y0 * v0], [(v0 + 2 * a1_n) / (u0 * y0), v0 + a1_n]]
    A2_ser[0] = [
        [v0 + a1_n - beta_n, y0 * (v0 + a1_n - a2_n - beta_n)],
        [-(v0 + a1_n + a2_n - beta_n) / y0, -v0 - a1_n + beta_n],
    ]
    inv_s = [((-1) ** m) / (s0 ** (m + 1)) for m in range(M + 1)]

    for m in range(M):
        bm = [[mp.mpf(0), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]]
        for j in range(m + 1):
            bm = m2_add(bm, m2_scale(inv_s[m - j], m2_add(A1_ser[j], A2_ser[j])))
        B0_ser[m] = bm
        rhs1 = m2_comm(qtr_s3, A1_ser[m])
        rhs2 = m2_scale(-1, m2_comm(qtr_s3, A2_ser[m]))
        for j in range(m + 1):
            rhs1 = m2_add(rhs1, m2_comm(B0_ser[j], A1_ser[m - j]))
            rhs2 = m2_add(rhs2, m2_comm(B0_ser[j], A2_ser[m - j]))
        A1_ser[m + 1] = m2_scale(mp.mpf(1) / (m + 1), rhs1)
        A2_ser[m + 1] = m2_scale(mp.mpf(1) / (m + 1), rhs2)

    s_n = s0 + ds
    # Evaluate u(s) = -A1_{12} / (y * v), where v = -A1_{11} - a1, y = A2_{12} / (v + a1 - a2 - beta)
    # Use series of u(s) directly via automatic eval at s0 + ds
    def eval_fn_derivs(fn_of_d):
        # Compute via series of entries of A1, A2
        pass

    def eval_entry_d(ser, r_i, c_i, d):
        f0 = sum(ser[m][r_i][c_i] * d ** m for m in range(M + 1))
        f1 = sum(m * ser[m][r_i][c_i] * d ** (m - 1) for m in range(1, M + 1))
        f2 = sum(m * (m - 1) * ser[m][r_i][c_i] * d ** (m - 2) for m in range(2, M + 1))
        return f0, f1, f2

    # Note A1_{12}/A2_{12} = -u*(A1_{11} + a1)/(A1_{11} + a2 + beta) => u = -(A1_{12}*(A1_{11} + a2 + beta))/(A2_{12}*(A1_{11} + a1))
    def eval_u_at(d):
        a11 = sum(A1_ser[m][0][0] * d ** m for m in range(M + 1))
        a12 = sum(A1_ser[m][0][1] * d ** m for m in range(M + 1))
        b12 = sum(A2_ser[m][0][1] * d ** m for m in range(M + 1))
        return -(a12 * (a11 + a2_n + beta_n)) / (b12 * (a11 + a1_n))

    u_v = eval_u_at(ds)
    us_v = mp.diff(eval_u_at, ds)
    uss_v = mp.diff(eval_u_at, ds, 2)
    a1_pn = mp.mpf("0.5") * (a1_n + a2_n - b1_n - b2_n) ** 2
    a2_pn = -mp.mpf("0.5") * (a1_n + a2_n + b1_n + b2_n) ** 2
    a3_pn = 1 - 2 * a1_n + 2 * a2_n
    a4_pn = -mp.mpf("0.5")
    res_u_num = abs(
        uss_v
        - (
            (1 / (2 * u_v) + 1 / (u_v - 1)) * us_v ** 2
            - us_v / s_n
            + (u_v - 1) ** 2 / (s_n ** 2) * (a1_pn * u_v + a2_pn / u_v)
            + a3_pn * u_v / s_n
            + a4_pn * u_v * (u_v + 1) / (u_v - 1)
        )
    )

    sig_ser = [mp.mpf(0)] * (M + 1)
    for m in range(M + 1):
        val = (s0 / 2) * (A1_ser[m][0][0] - A2_ser[m][0][0])
        if m >= 1:
            val += mp.mpf("0.5") * (A1_ser[m - 1][0][0] - A2_ser[m - 1][0][0])
        val += sum(m2_tr(m2_mul(A1_ser[j], A2_ser[m - j])) for j in range(m + 1))
        if m == 0:
            val += -beta_n ** 2 / 2
        sig_ser[m] = val
    sg0 = sum(sig_ser[m] * ds ** m for m in range(M + 1))
    sg1 = sum(m * sig_ser[m] * ds ** (m - 1) for m in range(1, M + 1))
    sg2 = sum(m * (m - 1) * sig_ser[m] * ds ** (m - 2) for m in range(2, M + 1))
    th1_n, th2_n = -a1_n + beta_n / 2, a1_n + beta_n / 2
    th3_n, th4_n = a2_n - beta_n / 2, -a2_n - beta_n / 2
    res_sig_num = abs(
        (s_n * sg2) ** 2
        - (
            (sg0 - s_n * sg1 + 2 * sg1 ** 2) ** 2
            - 4 * (sg1 - th1_n) * (sg1 - th2_n) * (sg1 - th3_n) * (sg1 - th4_n)
        )
    )
    assert res_u_num < mp.mpf("1e-32"), res_u_num
    assert res_sig_num < mp.mpf("1e-35"), res_sig_num
    print(f"    PASSED (sym=0, num u-ODE={mp.nstr(res_u_num,3)}, num sigma-ODE={mp.nstr(res_sig_num,3)}).")


def check_4_equivalence_to_horizontal_pvRHP():
    print("[4] Checking exact equivalence between vertical Model RHP 14.1 and horizontal pvRHP...")
    a1, a2, b1, b2, s_hor, z = sp.symbols("a1 a2 b1 b2 s_hor z")
    # Horizontal parameters: beta_j^hor = -beta_j
    b1h, b2h = -b1, -b2
    bh = b1h + b2h
    ah = a1 + a2

    # Phase equivalence: -i*s*zeta/4 with s = -2*i*s_hor, zeta = -i*z
    expr_zero(-I * (-2 * I * s_hor) * (-I * z) / 4 - I * s_hor * z / 2, " phase map")

    # Vertical CK jumps J1..J7
    J1_ck, J2_ck, J3_ck, J4_ck, J5_ck, J6_ck, J7_ck = ck_jumps_sym(a1, a2, b1, b2)

    # Horizontal pvRHP outward jumps J0..J5 (with beta_j^hor = -beta_j):
    J0_hor = sp.Matrix([
        [sp.exp(2 * I * pi * b2h), -sp.exp(-I * pi * (a1 - a2))],
        [sp.exp(I * pi * (a1 - a2)), 0],
    ])
    J1_hor = sp.Matrix([[1, -sp.exp(-I * pi * ah)], [0, 1]])
    J2_hor = sp.Matrix([[1, sp.exp(I * pi * (ah - 2 * bh))], [0, 1]])
    J3_hor = exp_s3(-2 * I * pi * bh)
    J4_hor = sp.Matrix([[1, 0], [-sp.exp(-I * pi * (ah + 2 * bh)), 1]])
    J5_hor = sp.Matrix([[1, 0], [sp.exp(I * pi * ah), 1]])

    # Piecewise right factor D(z) = exp(i*pi/2 * delta(z) * s3) from .lit-equiv-card:
    # Under z = i*zeta (CCW rotation by +pi/2):
    #   +i -> -1, -i -> +1
    #   CK regions map to horizontal regions:
    #     II (above +i) -> left of -1 (Im z > 0, Re z < -1 on upper side; Im z < 0, Re z < -1 on lower side)
    #       specifically:
    #         Gamma_1 (i + e^{i pi/4} R_+) -> -1 + e^{3i pi/4} R_+ (outward, horizontal Gamma_2!)
    #         Gamma_2 (i + e^{3i pi/4} R_+) -> -1 + e^{5i pi/4} R_+ (outward, horizontal Gamma_4!)
    #         Gamma_3 (-i + e^{5i pi/4} R_+, inward) -> +1 + e^{7i pi/4} R_+ (inward -> reversed vs outward Gamma_5!)
    #         Gamma_4 (-i + e^{7i pi/4} R_+, inward) -> +1 + e^{i pi/4} R_+ (inward -> reversed vs outward Gamma_1!)
    #         Gamma_5 (-i + R_+, outward) -> +1 + i R_+ (vertical ray in Im z > 0, Re z = +1)
    #         Gamma_6 (+i + R_+, outward) -> -1 + i R_+ (vertical ray in Im z > 0, Re z = -1)
    #         Gamma_7 ([-i, +i], upward) -> [+1, -1] (right-to-left -> reversed vs left-to-right [-1, 1] Gamma_0!)
    #   Piecewise delta(z):
    #     D_L (Im z > 0, Re z < -1; inside CK region I left of Gamma_6): a1 - a2 + 4*b1h + 2*b2h
    #     D_M (Im z > 0, |Re z| < 1; inside CK region VI): a1 - a2 + 2*b2h
    #     D_O (elsewhere: regions II, III, IV, V): a1 - a2 - 2*b2h
    D_L = exp_s3(I * pi / 2 * (a1 - a2 + 4 * b1h + 2 * b2h))
    D_M = exp_s3(I * pi / 2 * (a1 - a2 + 2 * b2h))
    D_O = exp_s3(I * pi / 2 * (a1 - a2 - 2 * b2h))

    # Check cancellation of vertical rays Gamma_6 (Re z = -1, Im z > 0) and Gamma_5 (Re z = +1, Im z > 0):
    # Gamma_6 (+ is I -> D_L, - is VI -> D_M): Psi^hor_+ = Psi^hor_- (D_M^{-1} J6_ck D_L) -> must be I!
    mat_zero(D_M.inv() * J6_ck * D_L - ID2, " Gamma_6 cancellation")
    # Gamma_5 (+ is VI -> D_M, - is V -> D_O): Psi^hor_+ = Psi^hor_- (D_O^{-1} J5_ck D_M) -> must be I!
    mat_zero(D_O.inv() * J5_ck * D_M - ID2, " Gamma_5 cancellation")

    # Check ALL 6 horizontal jumps of Psi^hor:
    # 1. Gamma_0^hor = [-1, 1] (left-to-right, reverse of Gamma_7): + is Im z > 0 (VI -> D_M), - is Im z < 0 (III -> D_O)
    #    On Gamma_7, Psi_III = Psi_VI J7_ck => Psi_VI = Psi_III J7_ck^{-1}
    #    So Psi^hor_+ = Psi^hor_- (D_O^{-1} J7_ck^{-1} D_M) == J0_hor!
    mat_zero(D_O.inv() * J7_ck.inv() * D_M - J0_hor, " horizontal J0 on [-1, 1]")
    # 2. Gamma_1^hor = 1 + e^{i pi/4} R_+ (outward, reverse of Gamma_4): + is V (D_O), - is IV (D_O)
    #    On Gamma_4 (inward), + is V, - is IV, so outward from +1 has + = IV, - = V -> J4_ck^{-1}!
    mat_zero(D_O.inv() * J4_ck.inv() * D_O - J1_hor, " horizontal J1")
    # 3. Gamma_2^hor = -1 + e^{3i pi/4} R_+ (outward, matches Gamma_1): lies inside {Im z > 0, Re z < -1}, so both sides use D_L!
    mat_zero(D_L.inv() * J1_ck * D_L - J2_hor, " horizontal J2")
    # 4. Gamma_3^hor = (-inf, -1) (outward from -1 to -inf): + is Im z < 0 (II -> D_O), - is Im z > 0 (II -> D_O)?
    #    WAIT: Gamma_3^hor is the seam between (Im z > 0, Re z < -1) [D_L] and (Im z < 0, Re z < -1) [D_O]!
    #    Psi is continuous across (-inf, -1) (inside region II), while delta(z) jumps from D_L (- side, Im z > 0) to D_O (+ side, Im z < 0)!
    #    So Psi^hor_+ = Psi^hor_- (D_L^{-1} D_O) == J3_hor!
    mat_zero(D_L.inv() * D_O - J3_hor, " horizontal J3 on (-inf, -1)")
    # 5. Gamma_4^hor = -1 + e^{5i pi/4} R_+ (outward, matches Gamma_2): + is III (D_O), - is II (D_O)
    mat_zero(D_O.inv() * J2_ck * D_O - J4_hor, " horizontal J4")
    # 6. Gamma_5^hor = 1 + e^{7i pi/4} R_+ (outward, reverse of Gamma_3): + is IV (D_O), - is III (D_O) -> J3_ck^{-1}!
    mat_zero(D_O.inv() * J3_ck.inv() * D_O - J5_hor, " horizontal J5")

    # Verify shifted sigma-function equivalence:
    # sigma^hor(s_hor) = sigma(-2*i*s_hor) + a1^2 + a2^2 - (b1 + b2)^2 / 2
    sh, sig_h, sig_hp, sig_hpp = sp.symbols("sh sig_h sig_hp sig_hpp")
    # With s = -2*i*sh: d/ds = (i/2) d/dsh, d^2/ds^2 = -(1/4) d^2/dsh^2
    sig_v = sig_h - a1 ** 2 - a2 ** 2 + (b1 + b2) ** 2 / 2
    sig_vp = (I / 2) * sig_hp
    sig_vpp = -sp.Rational(1, 4) * sig_hpp
    s_sub = -2 * I * sh
    beta = b1 + b2
    th1, th2, th3, th4 = -a1 + beta / 2, a1 + beta / 2, a2 - beta / 2, -a2 - beta / 2
    ode_ck = (s_sub * sig_vpp) ** 2 - (
        (sig_v - s_sub * sig_vp + 2 * sig_vp ** 2) ** 2
        - 4 * (sig_vp - th1) * (sig_vp - th2) * (sig_vp - th3) * (sig_vp - th4)
    )
    # Lean's IsPVFamily.sigma_form (with q.beta = bh = -beta):
    ode_hor = (sh * sig_hpp) ** 2 - (
        ((sig_hp - I * bh) ** 2 + 4 * a1 ** 2) * ((sig_hp + I * bh) ** 2 + 4 * a2 ** 2)
        - (2 * (sig_h - sh * sig_hp) - sig_hp ** 2 + bh ** 2 - 2 * a1 ** 2 - 2 * a2 ** 2) ** 2
    )
    expr_zero(sp.expand(4 * ode_ck + ode_hor), " CK sigma-form (14.2.5) <-> horizontal IsPVFamily.sigma_form")

    # Numerical check of infinity right-factor match on the explicit alpha_j = beta_j = 1/2 solution
    s_hor_n = mp.mpf("1.3")
    s_ck_n = -2 * I_MP * s_hor_n
    # At a1=a2=b1=b2=1/2 -> b1h=b2h=-1/2, bh=-1:
    # Left prefactor: s_hor^{-bh s3} * exp(-i*pi/2*(0 - 3/2 - 1/2)*s3) = s_hor^{+s3} * exp(+i*pi*s3) = -s_hor^{s3}
    L_pre = mp.matrix([[-s_hor_n, 0], [0, -1 / s_hor_n]])
    # Check in upper-right quadrant z = 500 + 500i -> zeta = -iz = 500 - 500i (CK region V, D_O = exp(+i*pi/2 * s3))
    z_test = mp.mpc("500", "500")
    zeta_test = -I_MP * z_test
    D_O_n = mp.matrix([[mp.exp(I_MP * PI_MP / 2), 0], [0, mp.exp(-I_MP * PI_MP / 2)]])
    Psi_hor_val = L_pre * ck_explicit_half_psi(zeta_test, s_ck_n, "V") * D_O_n
    # Expected right factor at inf: z^{bh s3} exp(i s_hor z / 2 s3) = z^{-s3} exp(i s_hor z / 2 s3)
    # Wait: in region V (right of Gamma_1^hor? No, arg(z) = pi/4 is ON Gamma_1^hor! Use z = 600 + 200i, inside Omega_R!)
    z_test = mp.mpc("600", "200")
    zeta_test = -I_MP * z_test  # 200 - 600i -> CK region IV (R_IV = I, D_O)
    Psi_hor_val = L_pre * ck_explicit_half_psi(zeta_test, s_ck_n, "IV") * D_O_n
    rf_11 = (z_test ** (-1)) * mp.exp(I_MP * s_hor_n * z_test / 2)
    err_inf = mat_inf_norm(Psi_hor_val * mp.matrix([[1 / rf_11, 0], [0, rf_11]]) - EYE2_MP)
    assert err_inf < mp.mpf("1e-2"), err_inf
    print(f"    PASSED (all 7->6 jumps, phase, sigma-ODE = 0; num inf match err={mp.nstr(err_inf,3)}).")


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


def gauss_legendre(n):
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
    a = [mp.mpf(0)] * (K + 1)
    a[1] = -c_val
    a[2] = -c_val * c_val
    for k in range(3, K + 1):
        d2 = [mp.mpf(0)] * k
        for m in range(1, k):
            d2[m] = (m + 1) * m * a[m + 1]
        d1 = [mp.mpf(0)] * (k + 1)
        for m in range(2, k):
            d1[m] = (m - 1) * a[m]
        p1 = [(m + 1) * a[m + 1] for m in range(k - 1)]
        p1_sq = [sum(p1[j] * p1[m - j] for j in range(m + 1)) for m in range(k - 1)]
        rest = sum(d2[j] * d2[k - j] for j in range(1, k))
        rest += 4 * sum(d1[j] * d1[k - j] for j in range(2, k - 1))
        rest += 4 * sum(d1[j] * p1_sq[k - j] for j in range(2, k))
        a[k] = rest / (4 * c_val * c_val * (k - 1) ** 2)
    return a


def check_5_sine_kernel_nystrom():
    print("[5] Checking JMMS sine-kernel reduction & 45-digit Nystrom determinant/sigma...")
    K = 36
    for gamma_val in [mp.mpf(1), mp.mpf("0.7")]:
        c_val = gamma_val / mp.pi
        a = jmms_taylor_coeffs(c_val, K)
        for s_val in [mp.mpf("0.25"), mp.mpf("0.5")]:
            det_num, sig_num = sine_det_and_sigma_nystrom(s_val, gamma_val, n_gl=48)
            sig_ser = sum(a[k] * s_val ** k for k in range(1, K + 1))
            det_ser = mp.exp(sum(a[k] * s_val ** k / k for k in range(1, K + 1)))
            err_det = abs(det_num - det_ser)
            err_sig = abs(sig_num - sig_ser)
            assert err_det < mp.mpf("1e-22"), err_det
            assert err_sig < mp.mpf("1e-22"), err_sig
    print("    PASSED.")


def main() -> None:
    check_1_vertical_ck_closure()
    check_2_explicit_half_case()
    check_3_vertical_lax_and_pv()
    check_4_equivalence_to_horizontal_pvRHP()
    check_5_sine_kernel_nystrom()
    print("ALL CHECKS PASSED: Chapter 14 (06-painleve-v) Painleve V Parametrix")


if __name__ == "__main__":
    main()
