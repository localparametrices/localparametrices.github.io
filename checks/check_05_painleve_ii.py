#!/usr/bin/env python3
"""Symbolic (SymPy) and numerical (mpmath) checks for Chapter 5: Painleve II Parametrix."""

import sys
import sympy as sp
import mpmath as mp


def mat_simplify(M):
    return sp.Matrix([[sp.simplify(e) for e in row] for row in M.tolist()])


def mat_expand(M):
    return sp.Matrix([[sp.expand(e) for e in row] for row in M.tolist()])


def mat_conj(M):
    return sp.Matrix([[sp.conjugate(e) for e in row] for row in M.tolist()])


def mat_diff_s(M, s, u_pp_rule):
    return sp.Matrix(
        [[sp.simplify(sp.diff(e, s).subs(u_pp_rule)) for e in row] for row in M.tolist()]
    )


def poly_coeff_matrix(M, var, power):
    return sp.Matrix([[sp.simplify(e.coeff(var, power)) for e in row] for row in M.tolist()])


def L_mat(x):
    return sp.Matrix([[1, 0], [x, 1]])


def U_mat(x):
    return sp.Matrix([[1, x], [0, 1]])


def check_monodromy_and_gauge():
    print("[1] Checking cyclic monodromy relation, Stokes triples, and gauge equivalence...")
    s1, s2, s3 = sp.symbols("s1 s2 s3")
    sigma1 = sp.Matrix([[0, 1], [1, 0]])
    sigma2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sigma3 = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)

    S = [L_mat(s1), U_mat(s2), L_mat(s3), U_mat(s1), L_mat(s2), U_mat(s3)]
    for k in range(3):
        assert mat_simplify(sigma1 * S[k] * sigma1 - S[k + 3]) == sp.zeros(2, 2)
        assert sp.simplify(S[k].det() - 1) == 0
        assert sp.simplify(S[k + 3].det() - 1) == 0

    prod = S[0] * S[1] * S[2] * S[3] * S[4] * S[5]
    rel = s1 + s2 + s3 + s1 * s2 * s3
    expected_factor = sp.Matrix(
        [
            [s2, 1 + s2 * s3],
            [1 + s1 * s2, s1 + s3 + s1 * s2 * s3],
        ]
    )
    assert mat_simplify(prod - I2 - rel * expected_factor) == sp.zeros(2, 2)
    assert mat_simplify((prod - I2).subs(s3, -(s1 + s2) / (1 + s1 * s2))) == sp.zeros(2, 2)
    assert sp.simplify(expected_factor.subs(s2, 0)[0, 1] - 1) == 0
    assert sp.simplify(expected_factor.subs(s2, 0)[1, 0] - 1) == 0

    k_real = sp.Symbol("k", real=True)
    for name, triple in [
        ("trivial", (0, 0, 0)),
        ("Hastings-McLeod", (1, 0, -1)),
        ("negative Hastings-McLeod", (-1, 0, 1)),
        ("Ablowitz-Segur (real)", (k_real, 0, -k_real)),
    ]:
        subs = {s1: triple[0], s2: triple[1], s3: triple[2]}
        assert sp.simplify(rel.subs(subs)) == 0, f"Cyclic constraint failed for {name}"
        assert mat_simplify((prod - I2).subs(subs)) == sp.zeros(2, 2), f"Product failed for {name}"

    D = sp.diag(sp.exp(-sp.I * sp.pi / 4), sp.exp(sp.I * sp.pi / 4))
    Dinv = sp.diag(sp.exp(sp.I * sp.pi / 4), sp.exp(-sp.I * sp.pi / 4))
    assert mat_simplify(D * Dinv - I2) == sp.zeros(2, 2)
    assert mat_simplify(D * sigma1 * Dinv - sigma2) == sp.zeros(2, 2)
    assert mat_simplify(D * sigma3 * Dinv - sigma3) == sp.zeros(2, 2)

    ts1, ts2, ts3 = sp.symbols("ts1 ts2 ts3")
    tS = [L_mat(ts1), U_mat(ts2), L_mat(ts3), U_mat(-ts1), L_mat(-ts2), U_mat(-ts3)]
    gauge_subs = {s1: -sp.I * ts1, s2: sp.I * ts2, s3: -sp.I * ts3}
    for k in range(6):
        assert mat_simplify((D * S[k] * Dinv).subs(gauge_subs) - tS[k]) == sp.zeros(2, 2)
    for k in range(3):
        assert mat_simplify(sigma2 * tS[k] * sigma2 - tS[k + 3]) == sp.zeros(2, 2)

    tprod = tS[0] * tS[1] * tS[2] * tS[3] * tS[4] * tS[5]
    trel = ts1 - ts2 + ts3 + ts1 * ts2 * ts3
    texpected = sp.Matrix(
        [
            [ts2, -(1 + ts2 * ts3)],
            [1 + ts1 * ts2, -(ts1 + ts3 + ts1 * ts2 * ts3)],
        ]
    )
    assert mat_simplify(tprod - I2 - trel * texpected) == sp.zeros(2, 2)
    hm_t = {ts1: sp.I, ts2: 0, ts3: -sp.I}
    assert sp.simplify(trel.subs(hm_t)) == 0
    assert mat_simplify((tprod - I2).subs(hm_t)) == sp.zeros(2, 2)

    a1, u_sym = sp.symbols("a1 u")
    Psi1_gen = sp.Matrix([[a1, -sp.I * u_sym / 2], [sp.I * u_sym / 2, -a1]])
    tPsi1 = mat_simplify(D * Psi1_gen * Dinv)
    assert sp.simplify(-2 * tPsi1[0, 1] - u_sym) == 0
    assert sp.simplify(-2 * tPsi1[1, 0] - u_sym) == 0

    tPsi1_alt = mat_simplify(Dinv * Psi1_gen * D)
    assert sp.simplify(2 * tPsi1_alt[0, 1] - u_sym) == 0
    assert sp.simplify(2 * tPsi1_alt[1, 0] - u_sym) == 0
    assert mat_simplify((Dinv * S[0] * D).subs({s1: 1}) - L_mat(-sp.I)) == sp.zeros(2, 2)
    assert mat_simplify((Dinv * S[2] * D).subs({s3: -1}) - L_mat(sp.I)) == sp.zeros(2, 2)

    r2 = sp.Symbol("r2", real=True)
    real_subs = {s3: -sp.conjugate(s1), s2: sp.I * r2}
    for k in range(6):
        Sk = S[k].subs(real_subs)
        S7mk = S[5 - k].subs(real_subs)
        assert mat_simplify(sigma1 * mat_conj(Sk.inv()) * sigma1 - S7mk) == sp.zeros(2, 2)
    imag_map = {0: 2, 1: 1, 2: 0, 3: 5, 4: 4, 5: 3}
    for k, target in imag_map.items():
        Sk = S[k].subs(real_subs)
        St = S[target].subs(real_subs)
        assert mat_simplify(mat_conj(Sk.inv()) - St) == sp.zeros(2, 2)
    x1, y1 = sp.symbols("x1 y1", real=True)
    assert (
        sp.simplify(
            rel.subs({s1: x1 + sp.I * y1, s3: -(x1 - sp.I * y1), s2: sp.I * r2})
            - (2 * sp.I * y1 + (1 - x1**2 - y1**2) * sp.I * r2)
        )
        == 0
    )

    for k in range(6):
        assert mat_simplify(sigma3 * S[k] * sigma3 - S[k].subs({s1: -s1, s2: -s2, s3: -s3})) == sp.zeros(2, 2)
    print("    PASSED.")


def check_lax_pair_expansion_and_zc():
    print("[2] Checking Lax pair traces, formal expansion, Hamiltonian constant c0=0, and zero-curvature...")
    s = sp.Symbol("s", real=True)
    z = sp.Symbol("z")
    c0 = sp.Symbol("c0")
    u = sp.Function("u")(s)
    u_p = sp.diff(u, s)
    u_pp = sp.diff(u, s, 2)
    pii_rule = {u_pp: s * u + 2 * u**3}

    sigma1 = sp.Matrix([[0, 1], [1, 0]])
    sigma2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sigma3 = sp.Matrix([[1, 0], [0, -1]])

    A = -sp.I * (4 * z**2 + s + 2 * u**2) * sigma3 + 4 * u * z * sigma1 - 2 * u_p * sigma2
    B = -sp.I * z * sigma3 + u * sigma1

    assert sp.simplify(A.trace()) == 0
    assert sp.simplify(B.trace()) == 0

    assert mat_simplify(A.subs(z, -z) + sigma1 * A * sigma1) == sp.zeros(2, 2)
    assert mat_simplify(B.subs(z, -z) - sigma1 * B * sigma1) == sp.zeros(2, 2)

    A_s = sp.Matrix([[sp.diff(e, s) for e in row] for row in A.tolist()])
    B_z = sp.Matrix([[sp.diff(e, z) for e in row] for row in B.tolist()])
    ZC = mat_simplify(A_s - B_z + A * B - B * A)
    ZC_expected = -2 * (u_pp - s * u - 2 * u**3) * sigma2
    assert mat_simplify(ZC - ZC_expected) == sp.zeros(2, 2)
    assert mat_simplify(ZC.subs(pii_rule)) == sp.zeros(2, 2)

    H = sp.Rational(1, 2) * (u_p**2 - s * u**2 - u**4)
    assert sp.simplify(sp.diff(H, s).subs(pii_rule) + sp.Rational(1, 2) * u**2) == 0

    def build_and_check(H_expr):
        p2a = sp.Rational(1, 8) * u**2 - sp.Rational(1, 2) * H_expr**2
        p2b = sp.Rational(1, 4) * u_p + sp.Rational(1, 2) * u * H_expr
        p3a = sp.Function("p3a")(s)
        p3b = sp.I * sp.Rational(1, 2) * (sp.diff(p2b, s).subs(pii_rule) - u * p2a)

        P1 = sp.Matrix([[-sp.I * H_expr, -sp.I * u / 2], [sp.I * u / 2, sp.I * H_expr]])
        P2 = sp.Matrix([[p2a, p2b], [p2b, p2a]])
        P3 = sp.Matrix([[p3a, p3b], [-p3b, -p3a]])

        M_A = z**4 * sp.eye(2) + z**3 * P1 + z**2 * P2 + z * P3
        dM_dz_A = -z**2 * P1 - 2 * z * P2 - 3 * P3
        RA_poly = mat_expand(dM_dz_A + M_A * (-sp.I * (4 * z**2 + s) * sigma3) - A * M_A)

        M_B = z**3 * sp.eye(2) + z**2 * P1 + z * P2 + P3
        dM_ds_B = z**2 * mat_diff_s(P1, s, pii_rule) + z * mat_diff_s(P2, s, pii_rule) + mat_diff_s(P3, s, pii_rule)
        RB_poly = mat_expand(dM_ds_B + M_B * (-sp.I * z * sigma3) - B * M_B)

        return P1, P2, P3, RA_poly, RB_poly, M_B

    P1, P2, P3, RA_poly, RB_poly, M_B = build_and_check(H)

    for k in [2, 1, 0, -1]:
        assert poly_coeff_matrix(RA_poly, z, k + 4) == sp.zeros(2, 2), f"RA failed at z^{k}"
    RA_m2 = poly_coeff_matrix(RA_poly, z, 2)
    assert sp.simplify(RA_m2[0, 0]) == 0
    assert sp.simplify(RA_m2[1, 1]) == 0

    for k in [1, 0, -1, -2]:
        assert poly_coeff_matrix(RB_poly, z, k + 3) == sp.zeros(2, 2), f"RB failed at z^{k}"

    det_poly = sp.expand(M_B.det() - z**6)
    for k in [0, -1, -2, -3]:
        assert sp.simplify(det_poly.coeff(z, k + 6)) == 0, f"det(M)-1 failed at z^{k}"

    assert sp.simplify(2 * sp.I * P1[0, 1] - u) == 0
    assert sp.simplify(-2 * sp.I * P1[1, 0] - u) == 0
    assert sp.simplify(4 * (P2[0, 1] + P1[0, 0] * P1[0, 1]) - u_p) == 0
    assert sp.simplify(4 * (P2[1, 0] + P1[1, 1] * P1[1, 0]) - u_p) == 0
    assert sp.simplify(sp.I * P1[0, 0] - H) == 0
    assert sp.simplify(-sp.I * P1[1, 1] - H) == 0

    _, _, _, RA_c_poly, _, _ = build_and_check(H + c0)
    RA_c_m2 = poly_coeff_matrix(RA_c_poly, z, 2)
    assert sp.simplify(RA_c_m2[0, 0] - sp.I * c0) == 0
    assert sp.simplify(RA_c_m2[1, 1] + sp.I * c0) == 0
    for k in [2, 1, 0, -1]:
        assert poly_coeff_matrix(RA_c_poly, z, k + 4) == sp.zeros(2, 2)

    D = sp.diag(sp.exp(-sp.I * sp.pi / 4), sp.exp(sp.I * sp.pi / 4))
    Dinv = sp.diag(sp.exp(sp.I * sp.pi / 4), sp.exp(-sp.I * sp.pi / 4))
    tA = mat_simplify(D * A * Dinv)
    tB = mat_simplify(D * B * Dinv)
    assert sp.simplify(tA.trace()) == 0
    assert sp.simplify(tB.trace()) == 0
    tA_s = sp.Matrix([[sp.diff(e, s) for e in row] for row in tA.tolist()])
    tB_z = sp.Matrix([[sp.diff(e, z) for e in row] for row in tB.tolist()])
    tZC = mat_simplify(tA_s - tB_z + tA * tB - tB * tA)
    assert mat_simplify(tZC.subs(pii_rule)) == sp.zeros(2, 2)
    print("    PASSED.")


def check_vanishing_and_gluing_algebra():
    print("[3] Checking 4-ray vanishing-lemma jump, gluing conjugation, and quartic scaling...")
    k = sp.Symbol("k", real=True)
    S1 = L_mat(k)
    S3 = L_mat(-k)
    S4 = U_mat(k)
    S6 = U_mat(-k)

    J_plus = mat_simplify(S6 * S1)
    J_minus = mat_simplify((S3 * S4).inv())
    J0 = sp.Matrix([[1 - k**2, -k], [k, 1]])
    assert mat_simplify(J_plus - J0) == sp.zeros(2, 2)
    assert mat_simplify(J_minus - J0) == sp.zeros(2, 2)
    assert mat_simplify(J0 + J0.H - sp.diag(2 * (1 - k**2), 2)) == sp.zeros(2, 2)

    K = sp.Matrix([[0, -1], [1, 0]])
    S1_hm = L_mat(1)
    S3_hm = L_mat(-1)
    S4_hm = U_mat(1)
    S6_hm = U_mat(-1)
    assert mat_simplify(S3_hm.inv() - S1_hm) == sp.zeros(2, 2)
    assert mat_simplify(S4_hm.inv() - S6_hm) == sp.zeros(2, 2)
    assert mat_simplify(K.inv() * S6_hm * K - S1_hm) == sp.zeros(2, 2)
    assert mat_simplify(K.inv() * S4_hm.inv() * K - S1_hm) == sp.zeros(2, 2)

    th = sp.Symbol("th")
    eth = sp.diag(sp.exp(-sp.I * th), sp.exp(sp.I * th))
    assert mat_simplify(eth * K * eth - K) == sp.zeros(2, 2)
    phi_p = sp.Symbol("phi_p")
    ephi = sp.diag(sp.exp(phi_p), sp.exp(-phi_p))
    assert mat_simplify(ephi * K.inv() * ephi - K.inv()) == sp.zeros(2, 2)

    b = sp.Symbol("b", positive=True)
    t, phi_ang, eps, x = sp.symbols("t phi_ang eps x", real=True)
    integrand = ((b * sp.sin(phi_ang))**2 + t + b**2 / 2) * b**2 * sp.cos(phi_ang)**2 / (2 * sp.pi)
    mass = sp.simplify(sp.integrate(integrand, (phi_ang, -sp.pi / 2, sp.pi / 2)))
    assert sp.simplify(mass - (sp.Rational(3, 16) * b**4 + sp.Rational(1, 4) * t * b**2)) == 0
    assert sp.simplify(mass.subs({b: 2, t: -2}) - 1) == 0
    db = sp.Symbol("db")
    lin_eq = sp.expand(mass.subs({b: 2 + db * eps, t: -2 + eps}) - 1).coeff(eps, 1)
    db_sol = sp.solve(lin_eq, db)[0]
    assert sp.simplify(db_sol + sp.Rational(1, 4)) == 0
    a_lin = sp.expand(((t + b**2 / 2).subs({b: 2 + db_sol * eps, t: -2 + eps}))).coeff(eps, 1)
    assert sp.simplify(a_lin - sp.Rational(1, 2)) == 0
    N = sp.Symbol("N", positive=True)
    y = sp.Symbol("y", real=True)
    zeta_sub = (N / 4) ** sp.Rational(1, 3) * x
    s_sub = 2 ** (-sp.Rational(1, 3)) * N ** sp.Rational(2, 3) * eps
    lhs = sp.expand(N * sp.pi * sp.integrate((y**2 + eps / 2) / sp.pi, (y, 0, x)))
    rhs = sp.expand(sp.Rational(4, 3) * zeta_sub**3 + s_sub * zeta_sub)
    assert sp.simplify(lhs - rhs) == 0
    print("    PASSED.")


def check_airy_limit_numerical():
    print("[4] Checking linearized s -> +infinity Hastings-McLeod Airy limit numerically (mpmath)...")
    mp.mp.dps = 45

    def theta(w, s_val):
        return mp.mpf(4) / 3 * w**3 + s_val * w

    e1 = mp.exp(mp.j * mp.pi / 6)
    e3 = mp.exp(5 * mp.j * mp.pi / 6)
    e4 = mp.exp(-5 * mp.j * mp.pi / 6)
    e6 = mp.exp(-mp.j * mp.pi / 6)
    r_max = mp.mpf("3.5")

    for s_int in [1, 2, 3, 5, 8]:
        s_val = mp.mpf(s_int)
        ai = mp.airyai(s_val)

        int_s1 = mp.quad(lambda r: mp.exp(2 * mp.j * theta(r * e1, s_val)) * e1, [0, 1, 2, r_max])
        int_s3 = mp.quad(lambda r: mp.exp(2 * mp.j * theta(r * e3, s_val)) * e3, [0, 1, 2, r_max])
        u_rays_21 = (-2 * mp.j) * (-1 / (2 * mp.pi * mp.j)) * (int_s1 - int_s3)

        int_s4 = mp.quad(lambda r: mp.exp(-2 * mp.j * theta(r * e4, s_val)) * e4, [0, 1, 2, r_max])
        int_s6 = mp.quad(lambda r: mp.exp(-2 * mp.j * theta(r * e6, s_val)) * e6, [0, 1, 2, r_max])
        u_rays_12 = (2 * mp.j) * (-1 / (2 * mp.pi * mp.j)) * (int_s4 - int_s6)

        L = mp.sqrt(mp.mpf(18) / mp.sqrt(s_val))
        pts = [-L, -L / 2, 0, L / 2, L]
        w_p = lambda xi: mp.j * mp.sqrt(s_val) / 2 + xi
        w_m = lambda xi: -mp.j * mp.sqrt(s_val) / 2 + xi
        u_def_21 = (1 / mp.pi) * mp.quad(lambda xi: mp.exp(2 * mp.j * theta(w_p(xi), s_val)), pts)
        u_def_12 = (1 / mp.pi) * mp.quad(lambda xi: mp.exp(-2 * mp.j * theta(w_m(xi), s_val)), pts)

        for label, val in [
            ("rays_21", u_rays_21),
            ("rays_12", u_rays_12),
            ("def_21", u_def_21),
            ("def_12", u_def_12),
        ]:
            rel_err = abs(val - ai) / abs(ai)
            assert rel_err < mp.mpf("1e-22"), f"s={s_int}, {label}: rel_err={mp.nstr(rel_err, 6)}"
            assert abs(val.imag) < mp.mpf("1e-28"), f"s={s_int}, {label}: imag={mp.nstr(val.imag, 6)}"

        ai_lead = mp.exp(-mp.mpf(2) / 3 * s_val ** mp.mpf("1.5")) / (2 * mp.sqrt(mp.pi) * s_val ** mp.mpf("0.25"))
        print(
            f"    s={s_int}: Ai(s)={mp.nstr(ai, 12)}, "
            f"max_rel_err={mp.nstr(max(abs(v - ai)/abs(ai) for v in (u_rays_21, u_rays_12, u_def_21, u_def_12)), 3)}, "
            f"lead_ratio={mp.nstr(ai_lead / ai, 8)}"
        )

    print("    PASSED.")


def main():
    check_monodromy_and_gauge()
    check_lax_pair_expansion_and_zc()
    check_vanishing_and_gluing_algebra()
    check_airy_limit_numerical()
    print("ALL CHECKS PASSED FOR CHAPTER 5 (PAINLEVE II PARAMETRIX).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
