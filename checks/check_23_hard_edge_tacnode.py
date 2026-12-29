#!/usr/bin/env python3
"""Symbolic (SymPy) and numerical (mpmath) checks for Chapter 23:
4x4 Hard-Edge Tacnode Parametrix (Delvaux 2013, CMP 324, 715-766; arXiv:1204.4430).
"""

import sys
import sympy as sp
import mpmath as mp


def expr_simplify(e):
    return sp.simplify(sp.expand(e.rewrite(sp.exp)))


def mat_simplify(M):
    return sp.Matrix([[expr_simplify(e) for e in row] for row in M.tolist()])


def mat_conj(M):
    return sp.Matrix([[sp.conjugate(e) for e in row] for row in M.tolist()])


def E_mat(i, j, n=4):
    M = sp.zeros(n, n)
    M[i - 1, j - 1] = 1
    return M


def build_hard_edge_tacnode_jumps(e_pos, e_neg):
    """Return the 10 canonical outward jump matrices J_0, ..., J_9 of Delvaux (2013) Fig. 4.

    Parameters
    ----------
    e_pos : expr representing exp(+i * pi * nu)
    e_neg : expr representing exp(-i * pi * nu)
    where nu = alpha + 1/2 > -1/2.
    """
    I4 = sp.eye(4)
    J0 = sp.Matrix([
        [0, 0, 1, 0],
        [0, 1, 0, 0],
        [-1, 0, 0, 0],
        [0, 0, 0, 1],
    ])
    J1 = I4 + E_mat(3, 1)
    J2 = I4 - e_pos * E_mat(2, 1) + e_pos * E_mat(3, 4)
    J3 = I4 + e_neg * E_mat(1, 2) - e_neg * E_mat(4, 3)
    J4 = I4 - E_mat(4, 2)
    J5 = sp.Matrix([
        [1, 0, 0, 0],
        [0, 0, 0, -1],
        [0, 0, 1, 0],
        [0, 1, 0, 0],
    ])
    J6 = I4 - E_mat(4, 2)
    J7 = I4 - e_pos * E_mat(1, 2) + e_pos * E_mat(4, 3)
    J8 = I4 + e_neg * E_mat(2, 1) - e_neg * E_mat(3, 4)
    J9 = I4 + E_mat(3, 1)
    return [J0, J1, J2, J3, J4, J5, J6, J7, J8, J9]


def check_jumps_6ray_gauge_and_vanishing():
    print("[1] Checking 10-ray & 6-ray jumps, unit determinants, M->N gauge, reversals, and vanishing lemma...")
    I4 = sp.eye(4)
    nu = sp.Symbol("nu", real=True)
    alpha = sp.Symbol("alpha", real=True)
    e_pos = sp.exp(sp.I * sp.pi * nu)
    e_neg = sp.exp(-sp.I * sp.pi * nu)
    J = build_hard_edge_tacnode_jumps(e_pos, e_neg)

    # 1. Unit determinants on every outward ray
    for k, Jk in enumerate(J):
        assert sp.simplify(Jk.det() - 1) == 0, f"det(J_{k}) != 1"

    # 2. Quadrant commutation enabling the 6-ray collapse for ALL nu > -1/2
    for a, b in [(1, 2), (3, 4), (6, 7), (8, 9)]:
        assert mat_simplify(J[a] * J[b] - J[b] * J[a]) == sp.zeros(4, 4), (
            f"J_{a} and J_{b} do not commute"
        )

    J6 = [J[0], J[1] * J[2], J[3] * J[4], J[5], J[6] * J[7], J[8] * J[9]]
    J6_expected = [
        J[0],
        I4 - e_pos * E_mat(2, 1) + E_mat(3, 1) + e_pos * E_mat(3, 4),
        I4 + e_neg * E_mat(1, 2) - E_mat(4, 2) - e_neg * E_mat(4, 3),
        J[5],
        I4 - e_pos * E_mat(1, 2) - E_mat(4, 2) + e_pos * E_mat(4, 3),
        I4 + e_neg * E_mat(2, 1) + E_mat(3, 1) - e_neg * E_mat(3, 4),
    ]
    for k, (Jk6, Jk6_exp) in enumerate(zip(J6, J6_expected)):
        assert mat_simplify(Jk6 - Jk6_exp) == sp.zeros(4, 4), f"6-ray J_{k}^(6) mismatch"
        assert sp.simplify(Jk6.det() - 1) == 0, f"det(J_{k}^(6)) != 1"

    # 3. Exact reduction at nu = 0 (alpha = -1/2) to Ch. 17 soft-edge tacnode (trivial monodromy)
    prod_nu0 = I4
    for Jk in J:
        prod_nu0 = prod_nu0 * Jk.subs(nu, 0)
    assert prod_nu0 == I4, f"Soft-edge reduction nu=0 failed: {prod_nu0}"

    # 4. Exact M -> N gauge transformation (Delvaux 2013 eq. (7.28) & Fig. 12) with nu = alpha + 1/2
    P12 = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    D_mat = sp.diag(-sp.I, 1, 1, -sp.I)
    G = P12 * D_mat
    G_inv = G.inv()
    e_al_pos = sp.exp(sp.I * sp.pi * alpha)
    e_al_neg = sp.exp(-sp.I * sp.pi * alpha)
    J_N_expected = [
        sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0], [0, 0, 0, 1]]),
        I4 + E_mat(3, 2),
        I4 + e_al_pos * E_mat(1, 2) + e_al_pos * E_mat(3, 4),
        I4 - e_al_neg * E_mat(2, 1) - e_al_neg * E_mat(4, 3),
        I4 - E_mat(4, 1),
        sp.Matrix([[0, 0, 0, -1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0]]),
        I4 - E_mat(4, 1),
        I4 - e_al_pos * E_mat(2, 1) - e_al_pos * E_mat(4, 3),
        I4 + e_al_neg * E_mat(1, 2) + e_al_neg * E_mat(3, 4),
        I4 + E_mat(3, 2),
    ]
    for k in range(10):
        Jk_N = mat_simplify(G_inv * J[k].subs(nu, alpha + sp.Rational(1, 2)) * G)
        assert mat_simplify(Jk_N - J_N_expected[k]) == sp.zeros(4, 4), f"M->N jump mismatch on Gamma_{k}"

    # 5. Reversal check vs Delvaux (2013) Fig. 11 (T-RHP for squared Bessel paths) and Prop. 5.3 (R_- L->R)
    # In Fig. 11, Delta_1^+ and Delta_1^- are oriented INWARD toward 0 with constant prefactor jumps
    # J_T(Delta_1^+) = I - e^{+i pi alpha} E_12 - e^{+i pi alpha} E_34 = (J_N[2])^(-1)
    # J_T(Delta_1^-) = I - e^{-i pi alpha} E_12 - e^{-i pi alpha} E_34 = (J_N[8])^(-1)
    J_T_Delta1_plus = I4 - e_al_pos * E_mat(1, 2) - e_al_pos * E_mat(3, 4)
    J_T_Delta1_minus = I4 - e_al_neg * E_mat(1, 2) - e_al_neg * E_mat(3, 4)
    assert mat_simplify(J_N_expected[2] - J_T_Delta1_plus.inv()) == sp.zeros(4, 4)
    assert mat_simplify(J_N_expected[8] - J_T_Delta1_minus.inv()) == sp.zeros(4, 4)
    # On Gamma_5 = R_-, Delvaux Prop. 5.3 orients R_- left-to-right (inward), inverting J_5:
    J5_LtoR = sp.Matrix([[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0]])
    assert J[5] == J5_LtoR.inv()

    # 6. Vanishing-lemma real-axis foldings and rank-one positive semidefinite Hermitian part (Delvaux Sec. 6.2)
    J_real_pos = mat_simplify(J[8] * J[9] * J[0] * J[1] * J[2])
    J_real_pos_exp = sp.Matrix([
        [1, 0, 1, e_pos],
        [e_neg - e_pos, 1, e_neg, 1],
        [0, 0, 1, e_pos - e_neg],
        [0, 0, 0, 1],
    ])
    assert mat_simplify(J_real_pos - J_real_pos_exp) == sp.zeros(4, 4)

    J_real_neg = mat_simplify((J[3] * J[4] * J[5] * J[6] * J[7]).inv())
    J_real_neg_exp = sp.Matrix([
        [1, e_pos - e_neg, 1, e_pos],
        [0, 1, e_neg, 1],
        [0, 0, 1, 0],
        [0, 0, e_neg - e_pos, 1],
    ])
    assert mat_simplify(J_real_neg - J_real_neg_exp) == sp.zeros(4, 4)

    K_symp = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
    v_nu = sp.Matrix([1, e_neg, 0, 0])
    rank1 = 2 * v_nu * v_nu.H
    for label, J_real in [("R_+", J_real_pos), ("R_-", J_real_neg)]:
        J_van = J_real * (-K_symp)
        H_part = mat_simplify(J_van + J_van.H)
        assert mat_simplify(H_part - rank1) == sp.zeros(4, 4), f"Vanishing-lemma rank-1 failed on {label}"
    print("    PASSED.")


def check_local_monodromy_at_zero():
    print("[2] Checking exact 4x4 local monodromy around zeta = 0 (generic & logarithmic resonant cases)...")
    nu = sp.Symbol("nu", real=True)
    e_pos = sp.exp(sp.I * sp.pi * nu)
    e_neg = sp.exp(-sp.I * sp.pi * nu)
    J = build_hard_edge_tacnode_jumps(e_pos, e_neg)
    S_J = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]])

    # Full monodromy around 0 starting from Omega_5 (counterclockwise): J_6 J_7 J_8 J_9 J_0 J_1 J_2 J_3 J_4 J_5
    J_mono = sp.eye(4)
    for k in [6, 7, 8, 9, 0, 1, 2, 3, 4, 5]:
        J_mono = J_mono * J[k]
    J_mono = mat_simplify(J_mono)

    # Half-monodromy H = S_J * J_1 J_2 J_3 J_4 J_5 satisfies H^2 = J_mono (Delvaux eq. (5.12)-(5.14))
    H = mat_simplify(S_J * J[1] * J[2] * J[3] * J[4] * J[5])
    H_expected = sp.Matrix([
        [-e_pos, 0, 0, 0],
        [1, 0, 0, -e_neg],
        [0, -1, e_neg, -1],
        [-1, -e_pos, 0, e_neg - e_pos],
    ])
    assert mat_simplify(H - H_expected) == sp.zeros(4, 4), "Half-monodromy H mismatch"
    assert mat_simplify(H * H - J_mono) == sp.zeros(4, 4), "H^2 != J_mono"

    # Characteristic polynomial of H and J_mono
    t = sp.Symbol("t")
    char_H = sp.expand((H - t * sp.eye(4)).det())
    char_H_exp = sp.expand((t - e_neg) ** 2 * (t + e_pos) ** 2)
    assert expr_simplify(char_H - char_H_exp) == 0, f"charpoly(H) mismatch: {char_H}"

    char_M = sp.expand((J_mono - t * sp.eye(4)).det())
    char_M_exp = sp.expand((t - e_neg**2) ** 2 * (t - e_pos**2) ** 2)
    assert expr_simplify(char_M - char_M_exp) == 0, f"charpoly(J_mono) mismatch: {char_M}"

    # Verify 6-ray collapsed monodromy equals 10-ray monodromy identically
    J6 = [J[0], J[1] * J[2], J[3] * J[4], J[5], J[6] * J[7], J[8] * J[9]]
    J_mono_6 = mat_simplify(J6[4] * J6[5] * J6[0] * J6[1] * J6[2] * J6[3])
    assert mat_simplify(J_mono_6 - J_mono) == sp.zeros(4, 4)

    # Generic case (nu - 1/2 not in Z_{>=0}): explicit A_5 and A_1 from Delvaux Prop. 5.3
    c_nu = (e_pos + e_neg) / 2  # cos(nu * pi)
    A5 = sp.Matrix([
        [0, 1, -2 * c_nu, 1],
        [1, e_pos, 0, -e_neg],
        [1, 0, 0, 0],
        [0, 1, 0, 1],
    ])
    assert expr_simplify(A5.det() - (2 * c_nu * (e_pos + e_neg))) == 0  # det(A5) = 4 cos^2(nu*pi)
    assert mat_simplify(A5 * H - sp.diag(e_neg, e_neg, -e_pos, -e_pos) * A5) == sp.zeros(4, 4)
    assert mat_simplify(A5 * J_mono - sp.diag(e_neg**2, e_neg**2, e_pos**2, e_pos**2) * A5) == sp.zeros(4, 4)

    # Verify A_1 = A_5 J_6 J_7 J_8 J_9 J_0 J_1 matches Delvaux eq. (5.6)
    D_A1 = sp.diag(e_neg, e_neg, -e_pos, e_pos)
    A1_expected = D_A1 * sp.Matrix([
        [0, 0, -1, 2 * c_nu],
        [2 * c_nu, 1, e_neg, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
    ])
    A1_calc = mat_simplify(A5 * J[6] * J[7] * J[8] * J[9] * J[0] * J[1])
    assert mat_simplify(A1_calc - A1_expected) == sp.zeros(4, 4), "A_1 mismatch in Prop. 5.3"

    # Verify A_1^(-1) has exact 2x2 zero block in rows {2,3}, cols {1,2} (guarantees E(z) bounded at 0 for nu > 0)
    A1_inv = mat_simplify(A1_expected.inv())
    assert A1_inv[1, 0] == 0 and A1_inv[1, 1] == 0 and A1_inv[2, 0] == 0 and A1_inv[2, 1] == 0

    # Verify E(z) has NO jump across Gamma_5 = R_- (outward: + is LHP arg=-pi, - is UHP arg=+pi)
    # On outward Gamma_5: z_+^nu = |z|^nu e^{-i pi nu}, z_-^nu = |z|^nu e^{+i pi nu}.
    # M_+ = M_- J_5 => E_+ D_+ A_5 = E_- D_- A_4 J_5 => E_-^{-1} E_+ = D_- (A_4 J_5 A_5^{-1}) D_+^{-1}
    # where A_4 = A_5 J_6 J_7 J_8 J_9 J_0 J_1 J_2 J_3 J_4 => A_4 J_5 A_5^{-1} = A_5 J_mono A_5^{-1}!
    D_out_plus = sp.diag(e_neg, e_neg, e_pos, e_pos)    # (z_+/|z|)^{nu,nu,-nu,-nu} on LHP (+)
    D_out_minus = sp.diag(e_pos, e_pos, e_neg, e_neg)   # (z_-/|z|)^{nu,nu,-nu,-nu} on UHP (-)
    A4_J5_A5inv = sp.diag(e_neg**2, e_neg**2, e_pos**2, e_pos**2)
    assert mat_simplify(D_out_minus * A4_J5_A5inv * D_out_plus.inv() - sp.eye(4)) == sp.zeros(4, 4)

    # Resonant logarithmic case: nu - 1/2 in Z_{>=0} (alpha in Z_{>=0}), so e^{i pi nu} = sgn * i (sgn = +/- 1)
    for sgn in [1, -1]:
        ep = sgn * sp.I
        en = -sgn * sp.I
        J_res = build_hard_edge_tacnode_jumps(ep, en)
        H_res = mat_simplify(S_J * J_res[1] * J_res[2] * J_res[3] * J_res[4] * J_res[5])
        J_mono_res = mat_simplify(H_res * H_res)
        A5_res = sp.Matrix([
            [0, 1, 1, 0],
            [0, 0, 1, 0],
            [-sgn, sgn - sp.I, 0, sgn - sp.I],
            [0, sgn, 0, sgn],
        ])
        A1_res_exp = sp.Matrix([
            [-sgn * sp.I, 1, 1 - sgn * sp.I, sgn * sp.I],
            [0, 0, 1, sgn * sp.I],
            [0, sp.I, sgn + sp.I, 0],
            [0, 0, sp.I, 0],
        ])
        assert mat_simplify(A5_res * J_res[6] * J_res[7] * J_res[8] * J_res[9] * J_res[0] * J_res[1] - A1_res_exp) == sp.zeros(4, 4)
        # Jordan form of H_res and J_mono_res
        Jord_H = -sgn * sp.Matrix([
            [sp.I, 0, 1, 0],
            [0, sp.I, 0, 1],
            [0, 0, sp.I, 0],
            [0, 0, 0, sp.I],
        ])
        assert mat_simplify(A5_res * H_res * A5_res.inv() - Jord_H) == sp.zeros(4, 4)
        Jord_M = sp.Matrix([
            [-1, 0, 2 * sp.I, 0],
            [0, -1, 0, 2 * sp.I],
            [0, 0, -1, 0],
            [0, 0, 0, -1],
        ])
        assert mat_simplify(A5_res * J_mono_res * A5_res.inv() - Jord_M) == sp.zeros(4, 4)

        # Verify K(z) cancels the logarithmic jump on outward Gamma_5 = R_-
        # K(z) = [[z^nu I_2, (1/pi) z^nu log(z) I_2], [0, z^{-nu} I_2]]
        # For r = |z| > 0, L = log(r):
        # On outward Gamma_5: + is LHP (arg = -pi), - is UHP (arg = +pi)
        # z_+^nu = r^nu * (-sgn*i), log(z_+) = L - i*pi
        # z_-^nu = r^nu * (+sgn*i), log(z_-) = L + i*pi
        r_s, L_s = sp.symbols("r_s L_s", positive=True)
        nu_half = sp.Rational(1, 2) if sgn == 1 else sp.Rational(3, 2)
        K_plus = sp.Matrix([
            [r_s**nu_half * en, 0, (1 / sp.pi) * r_s**nu_half * en * (L_s - sp.I * sp.pi), 0],
            [0, r_s**nu_half * en, 0, (1 / sp.pi) * r_s**nu_half * en * (L_s - sp.I * sp.pi)],
            [0, 0, r_s**(-nu_half) * ep, 0],
            [0, 0, 0, r_s**(-nu_half) * ep],
        ])
        K_minus = sp.Matrix([
            [r_s**nu_half * ep, 0, (1 / sp.pi) * r_s**nu_half * ep * (L_s + sp.I * sp.pi), 0],
            [0, r_s**nu_half * ep, 0, (1 / sp.pi) * r_s**nu_half * ep * (L_s + sp.I * sp.pi)],
            [0, 0, r_s**(-nu_half) * en, 0],
            [0, 0, 0, r_s**(-nu_half) * en],
        ])
        assert sp.simplify(K_plus.det() - 1) == 0
        # E_-^{-1} E_+ = K_- * (A_4 J_5 A_5^{-1}) * K_+^{-1} = I_4
        assert mat_simplify(K_minus * Jord_M * K_plus.inv() - sp.eye(4)) == sp.zeros(4, 4)

    # High-precision mpmath eigenvalue verification of J_mono for non-integer alpha values
    mp.mp.dps = 60
    for al_str in ["-0.75", "-0.3", "0.25", "1.4"]:
        al_v = mp.mpf(al_str)
        nu_v = al_v + mp.mpf("0.5")
        ep_v = mp.exp(mp.j * mp.pi * nu_v)
        en_v = mp.exp(-mp.j * mp.pi * nu_v)
        J_num = [
            mp.matrix([[0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1]]),
            mp.eye(4) + mp.matrix([[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]),
            mp.matrix([[1, 0, 0, 0], [-ep_v, 1, 0, 0], [0, 0, 1, ep_v], [0, 0, 0, 1]]),
            mp.matrix([[1, en_v, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, -en_v, 1]]),
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1]]),
            mp.matrix([[1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0]]),
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1]]),
            mp.matrix([[1, -ep_v, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, ep_v, 1]]),
            mp.matrix([[1, 0, 0, 0], [en_v, 1, 0, 0], [0, 0, 1, -en_v], [0, 0, 0, 1]]),
            mp.eye(4) + mp.matrix([[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]),
        ]
        Jm_num = mp.eye(4)
        for k in [6, 7, 8, 9, 0, 1, 2, 3, 4, 5]:
            Jm_num = Jm_num * J_num[k]
        # Verify (Jm - e^{-2i pi nu} I)(Jm - e^{2i pi nu} I) = 0 (minimal polynomial of diagonalizable monodromy!)
        ev1 = mp.exp(-2 * mp.j * mp.pi * nu_v)
        ev2 = mp.exp(2 * mp.j * mp.pi * nu_v)
        min_poly_err = mp.mnorm((Jm_num - ev1 * mp.eye(4)) * (Jm_num - ev2 * mp.eye(4)))
        assert min_poly_err < mp.mpf("1e-50"), f"Monodromy minimal poly error for alpha={al_str}: {min_poly_err}"
        # Verify trace = 2*(ev1 + ev2) = -4*cos(2*pi*alpha) and det = 1
        assert abs(Jm_num[0, 0] + Jm_num[1, 1] + Jm_num[2, 2] + Jm_num[3, 3] - 2 * (ev1 + ev2)) < mp.mpf("1e-50")
        assert abs(mp.det(Jm_num) - 1) < mp.mpf("1e-50")
    print("    PASSED.")


def check_prefactor_branch_cuts_and_decay():
    print("[3] Checking asymptotic prefactor, branch-cut jumps on R_+/-, and exponential decay at infinity...")
    I4 = sp.eye(4)
    nu = sp.Symbol("nu", real=True)
    J = build_hard_edge_tacnode_jumps(sp.exp(sp.I * sp.pi * nu), sp.exp(-sp.I * sp.pi * nu))

    A = (1 / sp.sqrt(2)) * sp.Matrix([
        [1, 0, -sp.I, 0],
        [0, 1, 0, sp.I],
        [-sp.I, 0, 1, 0],
        [0, sp.I, 0, 1],
    ])
    assert mat_simplify(A.H * A - I4) == sp.zeros(4, 4)
    assert sp.simplify(A.det() - 1) == 0

    # Symbolic branch-cut jump checks on Gamma_0 and outward Gamma_5
    B_jump_G0 = sp.diag(sp.I, 1, -sp.I, 1)
    B_jump_G5 = sp.diag(1, sp.I, 1, -sp.I)
    assert mat_simplify(A.inv() * B_jump_G0 * A - J[0]) == sp.zeros(4, 4)
    assert mat_simplify(A.inv() * B_jump_G5 * A - J[5]) == sp.zeros(4, 4)

    # High-precision mpmath (60 dps) verification of branch-cut jumps, unit det, and exponential ray decay
    mp.mp.dps = 60
    A_mp = (1 / mp.sqrt(2)) * mp.matrix([
        [1, 0, -mp.j, 0],
        [0, 1, 0, mp.j],
        [-mp.j, 0, 1, 0],
        [0, mp.j, 0, 1],
    ])

    def Theta_diag(z, r1, r2, s, tau):
        mz = -z
        th1 = mp.mpf(2) / 3 * r1 * mp.power(mz, mp.mpf("1.5")) + 2 * s * mp.power(mz, mp.mpf("0.5"))
        th2 = mp.mpf(2) / 3 * r2 * mp.power(z, mp.mpf("1.5")) + 2 * s * mp.power(z, mp.mpf("0.5"))
        # Asymptotic diagonal factor is exp(-Theta(z)) = diag(e^{-th1+tau*z}, e^{-th2-tau*z}, e^{th1+tau*z}, e^{th2-tau*z})
        return [th1 - tau * z, th2 + tau * z, -th1 - tau * z, -th2 + tau * z]

    def P_as(z, r1, r2, s, tau):
        mz = -z
        B_mp = mp.diag([
            mp.power(mz, -mp.mpf("0.25")),
            mp.power(z, -mp.mpf("0.25")),
            mp.power(mz, mp.mpf("0.25")),
            mp.power(z, mp.mpf("0.25")),
        ])
        ths = Theta_diag(z, r1, r2, s, tau)
        return B_mp * A_mp * mp.diag([mp.exp(-t) for t in ths])

    r1_v, r2_v, s_v, tau_v = mp.mpf("1.0"), mp.mpf("1.0"), mp.mpf("-0.45"), mp.mpf("0.35")
    eps = mp.mpf("1e-50")
    J0_mp = mp.matrix([[0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1]])
    J5_mp = mp.matrix([[1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0]])

    for x in [mp.mpf("0.6"), mp.mpf("2.7"), mp.mpf("8.4")]:
        # Gamma_0 = R_+ (outward): + is UHP, - is LHP
        Pp0 = P_as(x + mp.j * eps, r1_v, r2_v, s_v, tau_v)
        Pm0 = P_as(x - mp.j * eps, r1_v, r2_v, s_v, tau_v)
        err0 = mp.mnorm(Pm0**-1 * Pp0 - J0_mp)
        assert err0 < mp.mpf("1e-30"), f"Gamma_0 branch-cut error {err0}"

        # Gamma_5 = R_- (outward 0 -> -infty): + is LHP, - is UHP
        Pp5 = P_as(-x - mp.j * eps, r1_v, r2_v, s_v, tau_v)
        Pm5 = P_as(-x + mp.j * eps, r1_v, r2_v, s_v, tau_v)
        err5 = mp.mnorm(Pm5**-1 * Pp5 - J5_mp)
        assert err5 < mp.mpf("1e-30"), f"Gamma_5 branch-cut error {err5}"

        # Unit determinant identically (even for r1 != r2!)
        z_test = x + mp.j * mp.mpf("1.3")
        det_val = mp.det(P_as(z_test, mp.mpf("1.2"), mp.mpf("0.8"), s_v, tau_v))
        assert abs(det_val - 1) < mp.mpf("1e-45"), f"det(P_as) != 1: {det_val}"

    # Exponential decay on all 8 non-real 10-ray rays (0 < phi1 < phi2 < pi/2 for r1=r2=1,
    # and 0 < phi1 < phi2 < pi/3 for general r1 != r2) and all 4 non-real 6-ray rays (+/- pi/3, +/- 2pi/3)
    for nu_str in ["-0.25", "0.5", "1.35", "2.0"]:
        nu_v = mp.mpf(nu_str)
        ep_v = mp.exp(mp.j * mp.pi * nu_v)
        en_v = mp.exp(-mp.j * mp.pi * nu_v)
        J_mp_list = [
            J0_mp,
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 0, 1]]),
            mp.matrix([[1, 0, 0, 0], [-ep_v, 1, 0, 0], [0, 0, 1, ep_v], [0, 0, 0, 1]]),
            mp.matrix([[1, en_v, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, -en_v, 1]]),
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1]]),
            J5_mp,
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 0, 1]]),
            mp.matrix([[1, -ep_v, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, ep_v, 1]]),
            mp.matrix([[1, 0, 0, 0], [en_v, 1, 0, 0], [0, 0, 1, -en_v], [0, 0, 0, 1]]),
            mp.matrix([[1, 0, 0, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 0, 1]]),
        ]
        # Test symmetric (r1=r2=1) with phi2 = 2*pi/5 > pi/3 (valid up to pi/2!)
        phi1, phi2 = mp.pi / 6, 2 * mp.pi / 5
        ray_angles_10 = {
            1: phi1, 2: phi2, 3: mp.pi - phi2, 4: mp.pi - phi1,
            6: -mp.pi + phi1, 7: -mp.pi + phi2, 8: -phi2, 9: -phi1,
        }
        R_big = mp.mpf("25")
        for k, ang in ray_angles_10.items():
            z = R_big * mp.exp(mp.j * ang)
            ths = Theta_diag(z, r1_v, r2_v, s_v, tau_v)
            Em = mp.diag([mp.exp(-t) for t in ths])
            Ep = mp.diag([mp.exp(t) for t in ths])
            diff = mp.mnorm(Em * J_mp_list[k] * Ep - mp.eye(4))
            assert diff < mp.mpf("1e-20"), f"10-ray decay failed on Gamma_{k} (nu={nu_str}): {diff}"

        # Test 6-ray collapse at +/- pi/3, +/- 2pi/3 even for asymmetric r1 != r2
        J6_mp = [
            J_mp_list[0],
            J_mp_list[1] * J_mp_list[2],
            J_mp_list[3] * J_mp_list[4],
            J_mp_list[5],
            J_mp_list[6] * J_mp_list[7],
            J_mp_list[8] * J_mp_list[9],
        ]
        for k, ang in [(1, mp.pi / 3), (2, 2 * mp.pi / 3), (4, -2 * mp.pi / 3), (5, -mp.pi / 3)]:
            z = R_big * mp.exp(mp.j * ang)
            ths = Theta_diag(z, mp.mpf("1.3"), mp.mpf("0.7"), s_v, tau_v)
            Em = mp.diag([mp.exp(-t) for t in ths])
            Ep = mp.diag([mp.exp(t) for t in ths])
            diff = mp.mnorm(Em * J6_mp[k] * Ep - mp.eye(4))
            assert diff < mp.mpf("1e-20"), f"6-ray decay failed on Gamma_{k}^(6) (nu={nu_str}): {diff}"
    print("    PASSED.")


def check_symmetries():
    print("[4] Checking Schwarz reflection, zeta -> -zeta parity, symplectic inverse-transpose, and dilation...")
    nu = sp.Symbol("nu", real=True)
    e_pos = sp.exp(sp.I * sp.pi * nu)
    e_neg = sp.exp(-sp.I * sp.pi * nu)
    J = build_hard_edge_tacnode_jumps(e_pos, e_neg)

    S_conj = sp.diag(1, 1, -1, -1)
    S_J = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]])
    K_symp = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
    A = (1 / sp.sqrt(2)) * sp.Matrix([
        [1, 0, -sp.I, 0], [0, 1, 0, sp.I], [-sp.I, 0, 1, 0], [0, sp.I, 0, 1]
    ])

    # 1. Schwarz reflection (real nu, r1, r2, s, tau):
    # Gamma_k -> Gamma_{(10-k) % 10} with swapped +/-, so S_conj * conj(J_k^{-1}) * S_conj = J_{(10-k)%10}
    for k in range(10):
        k_bar = (10 - k) % 10
        lhs = mat_simplify(S_conj * mat_conj(J[k].inv()) * S_conj)
        assert mat_simplify(lhs - J[k_bar]) == sp.zeros(4, 4), f"Schwarz jump failed at k={k}"
    assert mat_simplify(S_conj * mat_conj(A) * S_conj - A) == sp.zeros(4, 4)

    # 2. Inversion zeta -> -zeta: Gamma_k -> Gamma_{(k+5) % 10} preserving +/-
    # S_J * J_{(k+5)%10} * S_J = J_k
    for k in range(10):
        k_opp = (k + 5) % 10
        assert mat_simplify(S_J * J[k_opp] * S_J - J[k]) == sp.zeros(4, 4), f"Parity jump failed at k={k}"
    assert mat_simplify(S_J * A * S_J - A) == sp.zeros(4, 4)

    # Verify E(0) symmetry constraint E(0) = S_J E(0) S_conj => E(0) diag(1,1,-1,-1) E(0)^{-1} = S_J
    e1, e2, e3, e4, e5, e6, e7, e8 = sp.symbols("e1 e2 e3 e4 e5 e6 e7 e8")
    E0 = sp.Matrix([
        [1, 0, -1, 0],
        [1, 0, 1, 0],
        [0, 1, 0, 1],
        [0, -1, 0, 1],
    ]) * sp.Matrix([
        [e1, e2, 0, 0],
        [e3, e4, 0, 0],
        [0, 0, e5, e6],
        [0, 0, e7, e8],
    ])
    assert mat_simplify(S_J * E0 * S_conj - E0) == sp.zeros(4, 4)
    assert mat_simplify(E0 * S_conj * E0.inv() - S_J) == sp.zeros(4, 4)

    # 3. Symplectic inverse-transpose: M^{-T}(z; tau) = K M(z; -tau) K^{-1}
    # K * J_k^{-T} * K^{-1} = J_k
    for k in range(10):
        assert mat_simplify(K_symp * (J[k].inv().T) * K_symp.inv() - J[k]) == sp.zeros(4, 4), (
            f"Symplectic jump failed at k={k}"
        )
    assert mat_simplify(K_symp * (A.inv().T) * K_symp.inv() - A) == sp.zeros(4, 4)

    # 4. Dilation symmetry: diag(g^{1/2}, g^{1/2}, g^{-1/2}, g^{-1/2}) M(g^2 z; r1, r2, s, tau, nu)
    #    = M(z; g^3 r1, g^3 r2, g s, g^2 tau, nu)
    z, r1, r2, s, tau, gam = sp.symbols("z r1 r2 s tau gam", positive=True)
    th1_scaled = sp.Rational(2, 3) * (gam**3 * r1) * z ** sp.Rational(3, 2) + 2 * (gam * s) * z ** sp.Rational(1, 2) - (gam**2 * tau) * z
    th1_arg = sp.Rational(2, 3) * r1 * (gam**2 * z) ** sp.Rational(3, 2) + 2 * s * (gam**2 * z) ** sp.Rational(1, 2) - tau * (gam**2 * z)
    assert sp.simplify(th1_scaled - th1_arg) == 0

    # 5. M_1 structure implied by Schwarz reflection and zeta -> -zeta parity (for r1 = r2, real s, tau, nu)
    a, b, c, d, e, f, g, h = sp.symbols("a b c d e f g h", real=True)
    M1 = sp.Matrix([
        [a, b, sp.I * c, sp.I * d],
        [-b, -a, sp.I * d, sp.I * c],
        [sp.I * e, sp.I * f, -g, h],
        [sp.I * f, sp.I * e, -h, g],
    ])
    assert mat_simplify(mat_conj(M1) - S_conj * M1 * S_conj) == sp.zeros(4, 4)
    assert mat_simplify(-M1 - S_J * M1 * S_J) == sp.zeros(4, 4)
    # At tau = 0, symplectic symmetry forces -M1^T = K M1 K^{-1} => g = a, h = b
    M1_tau0 = M1.subs({g: a, h: b})
    assert mat_simplify(-M1_tau0.T - K_symp * M1_tau0 * K_symp.inv()) == sp.zeros(4, 4)
    print("    PASSED.")


def check_lax_pair_and_inhomogeneous_p2():
    print("[5] Checking 4x4 Lax pair (U, V, W), zeta=0 Fuchsian pole, and exact inhomogeneous P_II zero-curvature...")
    z = sp.Symbol("z")
    s, tau, nu = sp.symbols("s tau nu", real=True)
    a, b, c, d, e, f, g, h = sp.symbols("a b c d e f g h")

    M1 = sp.Matrix([
        [a, b, sp.I * c, sp.I * d],
        [-b, -a, sp.I * d, sp.I * c],
        [sp.I * e, sp.I * f, -g, h],
        [sp.I * f, sp.I * e, -h, g],
    ])
    S_J = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]])

    # 1. Derive U(z) from large-z expansion of (d_z M) M^{-1} + simple pole (nu/z) S_J at z = 0
    # Bare derivative for r1 = r2 = 1:
    U_bare = sp.Matrix([
        [tau, 0, sp.I * (1 - s / z), 0],
        [0, -tau, 0, sp.I * (1 + s / z)],
        [sp.I * (z - s), 0, tau, 0],
        [0, -sp.I * (z + s), 0, -tau],
    ])
    U_lead = sp.Matrix([
        [tau, 0, sp.I, 0],
        [0, -tau, 0, sp.I],
        [sp.I * (z - s), 0, tau, 0],
        [0, -sp.I * (z + s), 0, -tau],
    ])
    A_comm = sp.I * E_mat(3, 1) - sp.I * E_mat(4, 2)
    U_poly = mat_simplify(U_lead + M1 * A_comm - A_comm * M1)
    U_raw = mat_simplify(U_poly + (nu / z) * S_J)

    U_delvaux = sp.Matrix([
        [-c + tau, d + nu / z, sp.I, 0],
        [-d + nu / z, c - tau, 0, sp.I],
        [-sp.I * (-z + g + a + s), -sp.I * (b + h), c + tau, d - nu / z],
        [-sp.I * (b + h), -sp.I * (z + g + a + s), -d - nu / z, -c - tau],
    ])
    assert mat_simplify(U_raw - U_delvaux) == sp.zeros(4, 4), "U(z) mismatch with Delvaux (5.20)"
    assert sp.simplify(U_delvaux.trace()) == 0

    # Check Fuchsian residue matrix Res_{z=0} U(z) = nu * S_J has eigenvalues {+nu, +nu, -nu, -nu}
    Res0 = nu * S_J
    t = sp.Symbol("t")
    assert sp.factor((Res0 - t * sp.eye(4)).det()) == (t - nu) ** 2 * (t + nu) ** 2

    # 2. Extract exact z^{-1} identities from (I + M1/z + M2/z^2) U_bare (I - M1/z + (M1^2 - M2)/z^2) = U_raw
    M2 = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"m2_{i}{j}"))
    # Note: d/dz(B) B^{-1} = (1/(4z)) diag(-1,-1,1,1)
    U_exp = sp.expand(
        (sp.eye(4) + M1 / z + M2 / z**2) * U_bare * (sp.eye(4) - M1 / z + (M1**2 - M2) / z**2)
        + sp.diag(-1, -1, 1, 1) / (4 * z)
    )
    coeff_m1 = sp.Matrix(4, 4, lambda i, j: sp.simplify(sp.series(U_exp[i, j], z, sp.oo, 2).removeO().coeff(z, -1)))
    # Top-right 2x2 block of coeff_m1 is independent of M2 and must equal 0 (since top-right of nu*S_J is 0)!
    eq_13 = sp.simplify(coeff_m1[0, 2])
    eq_14 = sp.simplify(coeff_m1[0, 3])
    assert sp.simplify(eq_13 - sp.I * (a + c**2 - d**2 + g - s)) == 0
    assert sp.simplify(eq_14 - sp.I * (b - h - 2 * tau * d)) == 0

    # Subtract (1,2) and (3,4) entries of (coeff_m1 - nu*S_J) = 0 to eliminate M2 and get f (Delvaux eq. (5.24))!
    # Wait: check M2 dependence of coeff_m1[0,1] and coeff_m1[2,3]:
    # [M2, A_comm]_{1,2} = -i m2_{03}, [M2, A_comm]_{3,4} = -i m2_{03} => difference is M2-independent!
    diff_12_34 = sp.simplify((coeff_m1[0, 1] - nu) - (coeff_m1[2, 3] + nu))
    # Solve diff_12_34 = 0 for f using g+a and h relations!
    alg_gh = {g: -a - c**2 + d**2 + s, h: b - 2 * tau * d}
    f_sol = sp.solve(diff_12_34.subs(alg_gh), f)[0]
    f_delvaux = -2 * b * c + c**2 * d + 2 * tau * c * d + 2 * tau**2 * d - d**3 - 2 * s * d + nu
    assert sp.simplify(f_sol - f_delvaux) == 0, f"f identity mismatch: got {f_sol}"

    # 3. Build V(z) (s-deformation, Delvaux eq. (5.25)) and W(z) (tau-deformation, Delvaux eq. (5.40))
    V_delvaux = 2 * sp.Matrix([
        [c, d, -sp.I, 0],
        [d, c, 0, sp.I],
        [sp.I * (-z + a + g), sp.I * (b - h), -c, -d],
        [sp.I * (h - b), -sp.I * (z + a + g), -d, -c],
    ])
    W_delvaux = sp.Matrix([
        [z, -2 * b, 0, -2 * sp.I * d],
        [-2 * b, -z, 2 * sp.I * d, 0],
        [0, -2 * sp.I * f, z, -2 * h],
        [2 * sp.I * f, 0, -2 * h, -z],
    ])
    assert sp.simplify(V_delvaux.trace()) == 0
    assert sp.simplify(W_delvaux.trace()) == 0

    # Verify V(z) and W(z) directly from large-z expansions (d_s M)M^{-1} and (d_tau M)M^{-1}
    V_bare = sp.Matrix([
        [0, 0, -2 * sp.I, 0],
        [0, 0, 0, 2 * sp.I],
        [-2 * sp.I * z, 0, 0, 0],
        [0, -2 * sp.I * z, 0, 0],
    ])
    V_comm = -2 * sp.I * (E_mat(3, 1) + E_mat(4, 2))
    assert mat_simplify(V_bare + M1 * V_comm - V_comm * M1 - V_delvaux) == sp.zeros(4, 4)

    W_bare = sp.diag(z, -z, z, -z)
    W_comm = sp.diag(1, -1, 1, -1)
    assert mat_simplify(W_bare + M1 * W_comm - W_comm * M1 - W_delvaux) == sp.zeros(4, 4)

    # 4. Substitute exact inhomogeneous Painleve II parameterization (Delvaux Thm 2.3 & eq. (6.3))
    # sigma = 2^{2/3} (2s - tau^2)
    # q''(sigma) = sigma * q(sigma) + 2 * q(sigma)^3 - nu
    # u(sigma) = (q')^2 - sigma * q^2 - q^4 + 2 * nu * q  => u' = -q^2
    sig = sp.Symbol("sig")
    q = sp.Function("q")(sig)
    qp = sp.diff(q, sig)
    qpp = sp.diff(q, sig, 2)
    p2_rule = {qpp: sig * q + 2 * q**3 - nu}

    u_ham = qp**2 - sig * q**2 - q**4 + 2 * nu * q
    assert sp.simplify(sp.diff(u_ham, sig).subs(p2_rule) + q**2) == 0, "u' != -q^2"

    # Use cbrt2 symbol (cbrt2^3 = 2) for clean algebraic simplification
    c2 = sp.Symbol("c2", positive=True)  # c2 = 2^(1/3)
    sig_expr = c2**2 * (2 * s - tau**2)
    d_expr = q / c2
    c_expr = s**2 - u_ham / c2
    b_expr = (c_expr + tau) * d_expr - qp / c2**2
    h_expr = (c_expr - tau) * d_expr - qp / c2**2
    f_expr = (-2 * b_expr * c_expr + c_expr**2 * d_expr + 2 * tau * c_expr * d_expr
              + 2 * tau**2 * d_expr - d_expr**3 - 2 * s * d_expr + nu)

    p2_subs = {
        g: -a - c_expr**2 + d_expr**2 + s,
        c: c_expr, d: d_expr, b: b_expr, h: h_expr, f: f_expr,
    }
    U_p2 = U_delvaux.subs(p2_subs)
    V_p2 = V_delvaux.subs(p2_subs)
    W_p2 = W_delvaux.subs(p2_subs)

    def total_diff(expr, var):
        d_sig = sp.diff(sig_expr, var)
        return (sp.diff(expr, var) + sp.diff(expr, sig) * d_sig).subs(p2_rule)

    def mat_total_diff(M, var):
        return sp.Matrix([[total_diff(e, var) for e in row] for row in M.tolist()])

    def mat_diff_z(M):
        return sp.Matrix([[sp.diff(e, z) for e in row] for row in M.tolist()])

    # Eliminate s in terms of sig and tau: s = (sig / c2^2 + tau^2) / 2
    s_from_sig = (sig / c2**2 + tau**2) / 2

    def check_zero_matrix(M, label):
        for i in range(4):
            for j in range(4):
                expr_ij = M[i, j].subs(s, s_from_sig)
                num, _ = sp.fraction(sp.together(expr_ij))
                poly_c = sp.Poly(sp.expand(num), c2)
                reduced = sum(
                    coeff * (2 ** (deg // 3)) * (c2 ** (deg % 3))
                    for (deg,), coeff in poly_c.terms()
                )
                val = sp.cancel(reduced)
                assert val == 0, f"Zero-curvature {label} failed at ({i+1},{j+1}): {val}"
        print(f"    Zero-curvature [{label}] verified identically (4x4, arbitrary nu).")

    ZC_s = mat_total_diff(U_p2, s) - mat_diff_z(V_p2) + U_p2 * V_p2 - V_p2 * U_p2
    ZC_tau = mat_total_diff(U_p2, tau) - mat_diff_z(W_p2) + U_p2 * W_p2 - W_p2 * U_p2
    ZC_stau = mat_total_diff(V_p2, tau) - mat_total_diff(W_p2, s) + V_p2 * W_p2 - W_p2 * V_p2

    check_zero_matrix(ZC_s, "d_s U - d_z V + [U, V] = 0")
    check_zero_matrix(ZC_tau, "d_tau U - d_z W + [U, W] = 0")
    check_zero_matrix(ZC_stau, "d_tau V - d_s W + [V, W] = 0")

    # 5. Check Hastings-McLeod asymptotic matching:
    # q(sig) ~ nu/sig (sig -> +oo) => d = 2^{-1/3} * nu / (2^{5/3} s) = nu/(4s) at tau = 0!
    # q(sig) ~ sqrt(-sig/2) (sig -> -oo) => d = 2^{-1/3} * sqrt(-2^{5/3} s / 2) = sqrt(-s) at tau = 0!
    s_pos = sp.Symbol("s_pos", positive=True)
    sig_pos = sp.Integer(2) ** sp.Rational(2, 3) * (2 * s_pos)
    assert sp.simplify(sp.Integer(2) ** (-sp.Rational(1, 3)) * (nu / sig_pos) - nu / (4 * s_pos)) == 0
    assert sp.simplify(sp.Integer(2) ** (-sp.Rational(1, 3)) * sp.sqrt(sig_pos / 2) - sp.sqrt(s_pos)) == 0

    # 6. Check M_hat squaring transformation (Delvaux eq. (2.14)) and kernel vectors (2.19)
    # Verify det(diag(z^{1/4}, z^{-1/4}, z^{1/4}, z^{-1/4}) * diag([[1,-1],[1,1]], [[1,1],[-1,1]])) = 4
    T_fold = sp.Matrix([[1, -1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 0, -1, 1]])
    assert T_fold.det() == 4
    # Kernel numerator vanishes on diagonal u = v: [-1, 0, 1, 0] * [1, 0, 1, 0]^T = 0
    row_k = sp.Matrix([[-1, 0, 1, 0]])
    col_k = sp.Matrix([[1], [0], [1], [0]])
    assert (row_k * col_k)[0, 0] == 0
    print("    PASSED.")


def main():
    check_jumps_6ray_gauge_and_vanishing()
    check_local_monodromy_at_zero()
    check_prefactor_branch_cuts_and_decay()
    check_symmetries()
    check_lax_pair_and_inhomogeneous_p2()
    print("ALL CHECKS PASSED FOR CHAPTER 23 (4x4 HARD-EDGE TACNODE PARAMETRIX).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
