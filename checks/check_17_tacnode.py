#!/usr/bin/env python3
"""Symbolic (SymPy) and numerical (mpmath) checks for Chapter 17: 4x4 Tacnode Parametrix."""

import sys
import sympy as sp
import mpmath as mp


def mat_simplify(M):
    return sp.Matrix([[sp.simplify(e) for e in row] for row in M.tolist()])


def mat_conj(M):
    return sp.Matrix([[sp.conjugate(e) for e in row] for row in M.tolist()])


def E_mat(i, j, n=4):
    M = sp.zeros(n, n)
    M[i - 1, j - 1] = 1
    return M


def build_dkz_jumps():
    """Return the 10 canonical outward jump matrices J_0, ..., J_9 of DKZ (2011) Fig. 2.1."""
    I4 = sp.eye(4)
    J0 = sp.Matrix([
        [0, 0, 1, 0],
        [0, 1, 0, 0],
        [-1, 0, 0, 0],
        [0, 0, 0, 1],
    ])
    J1 = I4 + E_mat(3, 1)
    J2 = I4 - E_mat(2, 1) + E_mat(3, 4)
    J3 = I4 + E_mat(1, 2) - E_mat(4, 3)
    J4 = I4 - E_mat(4, 2)
    J5 = sp.Matrix([
        [1, 0, 0, 0],
        [0, 0, 0, -1],
        [0, 0, 1, 0],
        [0, 1, 0, 0],
    ])
    J6 = I4 - E_mat(4, 2)
    J7 = I4 - E_mat(1, 2) + E_mat(4, 3)
    J8 = I4 + E_mat(2, 1) - E_mat(3, 4)
    J9 = I4 + E_mat(3, 1)
    return [J0, J1, J2, J3, J4, J5, J6, J7, J8, J9]


def check_jumps_cyclic_and_6ray():
    print("[1] Checking 10-ray & 6-ray jumps, unit determinants, cyclic compatibility, and reversals...")
    I4 = sp.eye(4)
    J = build_dkz_jumps()

    # Unit determinants
    for k, Jk in enumerate(J):
        assert Jk.det() == 1, f"det(J_{k}) != 1"

    # Exact cyclic compatibility around origin: J_0 J_1 ... J_9 = I_4
    prod10 = I4
    for Jk in J:
        prod10 = prod10 * Jk
    assert prod10 == I4, f"10-ray cyclic product failed: {prod10}"

    # Quadrant commutation relations enabling the 6-ray collapse (Kuijlaars 2014)
    for a, b in [(1, 2), (3, 4), (6, 7), (8, 9)]:
        assert J[a] * J[b] == J[b] * J[a], f"J_{a} and J_{b} do not commute"

    # 6-ray collapsed contour (Kuijlaars 2014, Fig. 1)
    J6 = [J[0], J[1] * J[2], J[3] * J[4], J[5], J[6] * J[7], J[8] * J[9]]
    J6_expected = [
        J[0],
        sp.Matrix([[1, 0, 0, 0], [-1, 1, 0, 0], [1, 0, 1, 1], [0, 0, 0, 1]]),
        sp.Matrix([[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, -1, 1]]),
        J[5],
        sp.Matrix([[1, -1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, -1, 1, 1]]),
        sp.Matrix([[1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, -1], [0, 0, 0, 1]]),
    ]
    prod6 = I4
    for k, (Jk6, Jk6_exp) in enumerate(zip(J6, J6_expected)):
        assert Jk6 == Jk6_exp, f"6-ray jump J_{k}^(6) mismatch"
        assert Jk6.det() == 1, f"det(J_{k}^(6)) != 1"
        prod6 = prod6 * Jk6
    assert prod6 == I4, f"6-ray cyclic product failed: {prod6}"

    # Reversal relations vs. RMT / Brownian-motion steepest-descent contour (DKZ Fig. 3.1 & Fig. 6.4)
    # Reversed rays: Gamma_4, Gamma_5, Gamma_6, Gamma_7, Gamma_8
    J_rmt = [
        J[0],                       # Gamma_0: R_+ (L->R, matches outward)
        I4 + E_mat(3, 1),           # Gamma_1: upper Sigma_1 (L->R, matches outward)
        I4 - E_mat(2, 1) + E_mat(3, 4),  # Gamma_2: upper Gamma_r (upward, matches outward)
        I4 + E_mat(1, 2) - E_mat(4, 3),  # Gamma_3: upper Gamma_l (upward, matches outward)
        I4 + E_mat(4, 2),           # Gamma_4: upper Sigma_2 (L->R inward -> REVERSED)
        sp.Matrix([[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0]]),  # Gamma_5: R_- (L->R inward -> REVERSED)
        I4 + E_mat(4, 2),           # Gamma_6: lower Sigma_2 (L->R inward -> REVERSED)
        I4 + E_mat(1, 2) - E_mat(4, 3),  # Gamma_7: lower Gamma_l (upward inward -> REVERSED)
        I4 - E_mat(2, 1) + E_mat(3, 4),  # Gamma_8: lower Gamma_r (upward inward -> REVERSED)
        I4 + E_mat(3, 1),           # Gamma_9: lower Sigma_1 (L->R, matches outward)
    ]
    reversed_idx = {4, 5, 6, 7, 8}
    for k in range(10):
        if k in reversed_idx:
            assert J[k] == J_rmt[k].inv(), f"Reversed ray Gamma_{k} failed J_out = J_rmt^-1"
        else:
            assert J[k] == J_rmt[k], f"Matching ray Gamma_{k} failed J_out = J_rmt"

    # Vanishing-lemma real-axis collapse (DKZ Section 4)
    J_real = J[8] * J[9] * J[0] * J[1] * J[2]
    J_real_expected = sp.Matrix([
        [1, 0, 1, 1],
        [0, 1, 1, 1],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    assert J_real == J_real_expected
    assert (J[3] * J[4] * J[5] * J[6] * J[7]).inv() == J_real_expected

    # Hermitian part in vanishing lemma: J_van = J_real * [[0, -I2], [I2, 0]]
    K = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
    J_van = J_real * (-K)
    H_part = J_van + J_van.H
    v_vec = sp.Matrix([1, 1, 0, 0])
    assert H_part == 2 * v_vec * v_vec.H

    # Kernel rewriting from Omega_2 (M_hat) to Gamma_0^+ (M_+ on R_+) and Gamma_5^- (upper side of R_-)
    # In Omega_0 = (0, phi_1): M = M_hat * (J_1 J_2)^(-1) = M_hat * J_2^(-1) J_1^(-1)
    # Wait: crossing Gamma_1 from Omega_0 (-) to Omega_1 (+): M|_{Omega_1} = M|_{Omega_0} J_1
    # Crossing Gamma_2 from Omega_1 (-) to Omega_2 (+): M|_{Omega_2} = M|_{Omega_1} J_2 = M|_{Omega_0} J_1 J_2
    # Hence on Gamma_0^+ (boundary of Omega_0): M_+(x) = M_hat(x) (J_1 J_2)^(-1)
    # So M_hat(u) = M_+(u) J_1 J_2, and M_hat^(-1)(v) = (J_1 J_2)^(-1) M_+^(-1)(v)
    row_vec = sp.Matrix([[0, 0, 1, 1]])
    col_vec = sp.Matrix([[1], [1], [0], [0]])
    row_pos = row_vec * (J[1] * J[2]).inv()
    col_pos = (J[1] * J[2]) * col_vec
    assert row_pos == sp.Matrix([[-1, 0, 1, 0]]), f"Unexpected row_pos: {row_pos}"
    assert col_pos == sp.Matrix([[1], [0], [1], [0]]), f"Unexpected col_pos: {col_pos}"

    # On Gamma_5^- (upper side of R_-, boundary of Omega_4):
    # M|_{Omega_3} = M|_{Omega_2} J_3, M|_{Omega_4} = M|_{Omega_3} J_4 = M_hat J_3 J_4
    # So M_hat(u) = M_-(u) (J_3 J_4)^(-1) on R_- (recall - is upper half-plane on outward Gamma_5!)
    row_neg_upper = row_vec * (J[3] * J[4])
    col_neg_upper = (J[3] * J[4]).inv() * col_vec
    assert row_neg_upper == sp.Matrix([[0, -1, 0, 1]]), f"Unexpected row_neg_upper: {row_neg_upper}"
    assert col_neg_upper == sp.Matrix([[0], [1], [0], [1]]), f"Unexpected col_neg_upper: {col_neg_upper}"
    print("    PASSED.")


def check_prefactor_branch_cuts_and_decay():
    print("[2] Checking prefactor A, branch-cut jumps of B(z) A exp(-Theta(z)), and ray decay...")
    I4 = sp.eye(4)
    J = build_dkz_jumps()

    A = sp.Rational(1, 1) / sp.sqrt(2) * sp.Matrix([
        [1, 0, -sp.I, 0],
        [0, 1, 0, sp.I],
        [-sp.I, 0, 1, 0],
        [0, sp.I, 0, 1],
    ])
    assert mat_simplify(A.H * A - I4) == sp.zeros(4, 4)
    assert sp.simplify(A.det() - 1) == 0

    # Symbolic branch-cut check for B(z) = diag((-z)^(-1/4), z^(-1/4), (-z)^(1/4), z^(1/4))
    # On Gamma_0 = (0, +infty) outward: + is UHP (-z = r e^{-i pi}), - is LHP (-z = r e^{+i pi})
    # So (-z)_+^(1/4) / (-z)_-^(1/4) = e^{-i pi/2} = -i, while z^(1/4) is continuous.
    B_jump_G0 = sp.diag(sp.I, 1, -sp.I, 1)
    assert mat_simplify(A.inv() * B_jump_G0 * A - J[0]) == sp.zeros(4, 4)

    # On Gamma_5 = (-infty, 0) outward (0 -> -infty): + is LHP (z = r e^{-i pi}), - is UHP (z = r e^{+i pi})
    # So z_+^(1/4) / z_-^(1/4) = e^{-i pi/2} = -i, while (-z)^(1/4) is continuous.
    B_jump_G5 = sp.diag(1, sp.I, 1, -sp.I)
    assert mat_simplify(A.inv() * B_jump_G5 * A - J[5]) == sp.zeros(4, 4)

    # High-precision numerical verification with mpmath principal branches (60 dps)
    mp.mp.dps = 60
    A_mp = (1 / mp.sqrt(2)) * mp.matrix([
        [1, 0, -mp.j, 0],
        [0, 1, 0, mp.j],
        [-mp.j, 0, 1, 0],
        [0, mp.j, 0, 1],
    ])

    def P_as(z, r1, r2, s1, s2, tau):
        # Principal branches: mp.power uses principal Arg in (-pi, pi]
        mz = -z
        B_mp = mp.diag([mp.power(mz, -mp.mpf("0.25")), mp.power(z, -mp.mpf("0.25")),
                        mp.power(mz, mp.mpf("0.25")), mp.power(z, mp.mpf("0.25"))])
        th1 = mp.mpf(2) / 3 * r1 * mp.power(mz, mp.mpf("1.5")) + 2 * s1 * mp.power(mz, mp.mpf("0.5")) - r1**2 * tau * z
        th2 = mp.mpf(2) / 3 * r2 * mp.power(z, mp.mpf("1.5")) + 2 * s2 * mp.power(z, mp.mpf("0.5")) + r2**2 * tau * z
        th3 = -mp.mpf(2) / 3 * r1 * mp.power(mz, mp.mpf("1.5")) - 2 * s1 * mp.power(mz, mp.mpf("0.5")) - r1**2 * tau * z
        th4 = -mp.mpf(2) / 3 * r2 * mp.power(z, mp.mpf("1.5")) - 2 * s2 * mp.power(z, mp.mpf("0.5")) + r2**2 * tau * z
        E_mp = mp.diag([mp.exp(-th1), mp.exp(-th2), mp.exp(-th3), mp.exp(-th4)])
        return B_mp * A_mp * E_mp

    r1_v, r2_v, s1_v, s2_v, tau_v = mp.mpf("1.3"), mp.mpf("0.7"), mp.mpf("0.4"), mp.mpf("-0.6"), mp.mpf("0.25")
    eps = mp.mpf("1e-50")
    J0_mp = mp.matrix([[0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1]])
    J5_mp = mp.matrix([[1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0]])

    for x in [mp.mpf("0.5"), mp.mpf("2.3"), mp.mpf("7.1")]:
        # Gamma_0: + is x + i*eps, - is x - i*eps
        Pp = P_as(x + mp.j * eps, r1_v, r2_v, s1_v, s2_v, tau_v)
        Pm = P_as(x - mp.j * eps, r1_v, r2_v, s1_v, s2_v, tau_v)
        err0 = mp.mnorm(Pm**-1 * Pp - J0_mp)
        assert err0 < mp.mpf("1e-30"), f"Gamma_0 branch-cut error {err0}"

        # Gamma_5 (oriented 0 -> -infty): + is -x - i*eps (LHP), - is -x + i*eps (UHP)
        Pp5 = P_as(-x - mp.j * eps, r1_v, r2_v, s1_v, s2_v, tau_v)
        Pm5 = P_as(-x + mp.j * eps, r1_v, r2_v, s1_v, s2_v, tau_v)
        err5 = mp.mnorm(Pm5**-1 * Pp5 - J5_mp)
        assert err5 < mp.mpf("1e-30"), f"Gamma_5 branch-cut error {err5}"

        # Determinant check: det(P_as(z)) = exp(2*(r1^2 - r2^2)*tau*z)
        z_test = x + mp.j * mp.mpf("1.2")
        det_val = mp.det(P_as(z_test, r1_v, r2_v, s1_v, s2_v, tau_v))
        det_exp = mp.exp(2 * (r1_v**2 - r2_v**2) * tau_v * z_test)
        assert abs(det_val - det_exp) / abs(det_exp) < mp.mpf("1e-35")

    # Verify exponential decay of exp(-Theta(z)) * J_k * exp(+Theta(z)) - I on all 8 non-real 10-ray rays
    # and all 4 non-real 6-ray Kuijlaars rays
    phi1 = mp.pi / 6
    phi2 = mp.pi / 4
    ray_angles_10 = {
        1: phi1, 2: phi2, 3: mp.pi - phi2, 4: mp.pi - phi1,
        6: -mp.pi + phi1, 7: -mp.pi + phi2, 8: -phi2, 9: -phi1,
    }
    J_mp_list = [mp.matrix([[complex(e) for e in row] for row in Jk.tolist()]) for Jk in J]

    def Theta_diag(z, r1, r2, s1, s2, tau):
        mz = -z
        th1 = mp.mpf(2) / 3 * r1 * mp.power(mz, mp.mpf("1.5")) + 2 * s1 * mp.power(mz, mp.mpf("0.5")) - r1**2 * tau * z
        th2 = mp.mpf(2) / 3 * r2 * mp.power(z, mp.mpf("1.5")) + 2 * s2 * mp.power(z, mp.mpf("0.5")) + r2**2 * tau * z
        th3 = -mp.mpf(2) / 3 * r1 * mp.power(mz, mp.mpf("1.5")) - 2 * s1 * mp.power(mz, mp.mpf("0.5")) - r1**2 * tau * z
        th4 = -mp.mpf(2) / 3 * r2 * mp.power(z, mp.mpf("1.5")) - 2 * s2 * mp.power(z, mp.mpf("0.5")) + r2**2 * tau * z
        return [th1, th2, th3, th4]

    R_big = mp.mpf("25")
    for k, ang in ray_angles_10.items():
        z = R_big * mp.exp(mp.j * ang)
        ths = Theta_diag(z, r1_v, r2_v, s1_v, s2_v, tau_v)
        Em = mp.diag([mp.exp(-t) for t in ths])
        Ep = mp.diag([mp.exp(t) for t in ths])
        diff = mp.mnorm(Em * J_mp_list[k] * Ep - mp.eye(4))
        assert diff < mp.mpf("1e-20"), f"10-ray decay failed on Gamma_{k}: norm={diff}"

    # 6-ray Kuijlaars contour at +/- pi/3, +/- 2*pi/3
    J6_mp = [
        J_mp_list[0],
        J_mp_list[1] * J_mp_list[2],
        J_mp_list[3] * J_mp_list[4],
        J_mp_list[5],
        J_mp_list[6] * J_mp_list[7],
        J_mp_list[8] * J_mp_list[9],
    ]
    ray_angles_6 = {1: mp.pi / 3, 2: 2 * mp.pi / 3, 4: -2 * mp.pi / 3, 5: -mp.pi / 3}
    for k, ang in ray_angles_6.items():
        z = R_big * mp.exp(mp.j * ang)
        ths = Theta_diag(z, r1_v, r2_v, s1_v, s2_v, tau_v)
        Em = mp.diag([mp.exp(-t) for t in ths])
        Ep = mp.diag([mp.exp(t) for t in ths])
        diff = mp.mnorm(Em * J6_mp[k] * Ep - mp.eye(4))
        assert diff < mp.mpf("1e-20"), f"6-ray decay failed on Gamma_{k}^(6): norm={diff}"
    print("    PASSED.")


def check_decoupling_limit():
    print("[3] Checking exact decoupling limit into two independent 2x2 Airy RHPs (Ch. 1)...")
    I4 = sp.eye(4)
    J = build_dkz_jumps()

    # Exact algebraic factorization of the coupling on R
    lhs = J[2].inv() * (I4 + E_mat(1, 3)) * J[2]
    rhs = (I4 + E_mat(1, 3)) * (I4 + E_mat(2, 4)) * (I4 + E_mat(1, 4) + E_mat(2, 3))
    assert lhs == rhs, "Coupling factorization failed"

    # Chapter 1 Airy outward jumps and N_Airy
    sigma3 = sp.diag(1, -1)
    J_airy = [
        sp.Matrix([[1, 1], [0, 1]]),
        sp.Matrix([[1, 0], [-1, 1]]),
        sp.Matrix([[0, -1], [1, 0]]),
        sp.Matrix([[1, 0], [-1, 1]]),
    ]
    N_airy = (1 / sp.sqrt(2)) * sp.Matrix([[1, sp.I], [sp.I, 1]])
    assert J_airy[0] * J_airy[1] * J_airy[2] * J_airy[3] == sp.eye(2)

    # Check (2,4) block matches Chapter 1 Airy identically
    def sub2(M, idx):
        return sp.Matrix([[M[i, j] for j in idx] for i in idx])

    A = (1 / sp.sqrt(2)) * sp.Matrix([
        [1, 0, -sp.I, 0],
        [0, 1, 0, sp.I],
        [-sp.I, 0, 1, 0],
        [0, sp.I, 0, 1],
    ])
    assert mat_simplify(sub2(A, [1, 3]) - N_airy) == sp.zeros(2, 2)
    assert mat_simplify(sub2(A, [0, 2]) - sigma3 * N_airy * sigma3) == sp.zeros(2, 2)

    # Decoupled 4x4 jump matrices (setting cross-coupling E_14, E_23 to zero):
    # Block (2,4): Gamma_0 -> J_airy[0], Gamma_4 -> J_airy[1], Gamma_5 -> J_airy[2], Gamma_6 -> J_airy[3]
    # Block (1,3): Gamma_5 -> s3*J_airy[0]*s3, Gamma_9 -> s3*J_airy[1]*s3, Gamma_0 -> s3*J_airy[2]*s3, Gamma_1 -> s3*J_airy[3]*s3
    assert sub2(J[4], [1, 3]) == J_airy[1]
    assert sub2(J[5], [1, 3]) == J_airy[2]
    assert sub2(J[6], [1, 3]) == J_airy[3]
    assert sub2(J[9], [0, 2]) == sigma3 * J_airy[1] * sigma3
    assert sub2(J[0], [0, 2]) == sigma3 * J_airy[2] * sigma3
    assert sub2(J[1], [0, 2]) == sigma3 * J_airy[3] * sigma3

    # High-precision numerical verification of the exact decoupled 4x4 Airy matrix M^dec(z)
    mp.mp.dps = 50
    omega = mp.exp(2 * mp.j * mp.pi / 3)
    omega2 = mp.exp(-2 * mp.j * mp.pi / 3)

    def yk(k, z):
        w = [mp.mpf(1), omega, omega2][k]
        return w * mp.airyai(w * z)

    def ykp(k, z):
        w = [mp.mpf(1), omega, omega2][k]
        w2 = [mp.mpf(1), omega2, omega][k]
        return w2 * mp.airyai(w * z, derivative=1)

    def psi_airy(z):
        """Exact Chapter 1 Airy model RHP solution Psi_Airy(z)."""
        ang = mp.arg(z)
        s2p = mp.sqrt(2 * mp.pi)
        if 0 <= ang < 2 * mp.pi / 3:
            return s2p * mp.matrix([[yk(0, z), -yk(2, z)], [-mp.j * ykp(0, z), mp.j * ykp(2, z)]])
        elif 2 * mp.pi / 3 <= ang <= mp.pi:
            return s2p * mp.matrix([[-yk(1, z), -yk(2, z)], [mp.j * ykp(1, z), mp.j * ykp(2, z)]])
        elif -mp.pi < ang < -2 * mp.pi / 3:
            return s2p * mp.matrix([[-yk(2, z), yk(1, z)], [mp.j * ykp(2, z), -mp.j * ykp(1, z)]])
        else:
            return s2p * mp.matrix([[yk(0, z), yk(1, z)], [-mp.j * ykp(0, z), -mp.j * ykp(1, z)]])

    def M_dec(z, r1, r2, s1, s2, tau):
        w1 = mp.power(r1, mp.mpf(2) / 3) * (-z + 2 * s1 / r1)
        w2 = mp.power(r2, mp.mpf(2) / 3) * (z + 2 * s2 / r2)
        s3 = mp.diag([1, -1])
        L1 = mp.matrix([[1, 0], [-mp.j * s1**2 / r1, 1]])
        L2 = mp.matrix([[1, 0], [mp.j * s2**2 / r2, 1]])
        D1 = mp.diag([mp.power(r1, mp.mpf(1) / 6), mp.power(r1, -mp.mpf(1) / 6)])
        D2 = mp.diag([mp.power(r2, mp.mpf(1) / 6), mp.power(r2, -mp.mpf(1) / 6)])
        B13 = mp.exp(r1**2 * tau * z) * L1 * D1 * s3 * psi_airy(w1) * s3
        B24 = mp.exp(-r2**2 * tau * z) * L2 * D2 * psi_airy(w2)
        M = mp.zeros(4, 4)
        for a, i in enumerate([0, 2]):
            for b, j in enumerate([0, 2]):
                M[i, j] = B13[a, b]
        for a, i in enumerate([1, 3]):
            for b, j in enumerate([1, 3]):
                M[i, j] = B24[a, b]
        return M

    r1_v, r2_v, s1_v, s2_v, tau_v = mp.mpf("1.2"), mp.mpf("0.8"), mp.mpf("0.5"), mp.mpf("0.7"), mp.mpf("0.2")

    # Verify M_dec satisfies exact decoupled ODE d/dz M_dec = U^(0)(z) M_dec
    def U_dec(z, r1, r2, s1, s2, tau):
        c0 = s1**2 / r1
        ct0 = s2**2 / r2
        return mp.matrix([
            [-r1 * c0 + r1**2 * tau, 0, mp.j * r1, 0],
            [0, r2 * ct0 - r2**2 * tau, 0, mp.j * r2],
            [mp.j * (r1 * c0**2 - 2 * s1 + r1 * z), 0, r1 * c0 + r1**2 * tau, 0],
            [0, mp.j * (r2 * ct0**2 - 2 * s2 - r2 * z), 0, -r2 * ct0 - r2**2 * tau],
        ])

    z0 = mp.mpf("0.3") + mp.j * mp.mpf("1.7")
    h = mp.mpf("1e-9")
    # 4th-order central difference derivative
    dM = (
        -M_dec(z0 + 2 * h, r1_v, r2_v, s1_v, s2_v, tau_v)
        + 8 * M_dec(z0 + h, r1_v, r2_v, s1_v, s2_v, tau_v)
        - 8 * M_dec(z0 - h, r1_v, r2_v, s1_v, s2_v, tau_v)
        + M_dec(z0 - 2 * h, r1_v, r2_v, s1_v, s2_v, tau_v)
    ) / (12 * h)
    ode_err = mp.mnorm(dM - U_dec(z0, r1_v, r2_v, s1_v, s2_v, tau_v) * M_dec(z0, r1_v, r2_v, s1_v, s2_v, tau_v))
    assert ode_err < mp.mpf("1e-30"), f"Decoupled ODE error {ode_err}"

    # Verify large-z asymptotics M_dec(z) * (B(z) A exp(-Theta(z)))^(-1) = I + M1_dec/z + O(z^-2)
    A_mp = (1 / mp.sqrt(2)) * mp.matrix([
        [1, 0, -mp.j, 0], [0, 1, 0, mp.j], [-mp.j, 0, 1, 0], [0, mp.j, 0, 1]
    ])

    def P_as_inv(z):
        mz = -z
        B_inv = mp.diag([mp.power(mz, mp.mpf("0.25")), mp.power(z, mp.mpf("0.25")),
                         mp.power(mz, -mp.mpf("0.25")), mp.power(z, -mp.mpf("0.25"))])
        A_inv = (1 / mp.sqrt(2)) * mp.matrix([
            [1, 0, mp.j, 0], [0, 1, 0, -mp.j], [mp.j, 0, 1, 0], [0, -mp.j, 0, 1]
        ])
        th1 = mp.mpf(2) / 3 * r1_v * mp.power(mz, mp.mpf("1.5")) + 2 * s1_v * mp.power(mz, mp.mpf("0.5")) - r1_v**2 * tau_v * z
        th2 = mp.mpf(2) / 3 * r2_v * mp.power(z, mp.mpf("1.5")) + 2 * s2_v * mp.power(z, mp.mpf("0.5")) + r2_v**2 * tau_v * z
        th3 = -mp.mpf(2) / 3 * r1_v * mp.power(mz, mp.mpf("1.5")) - 2 * s1_v * mp.power(mz, mp.mpf("0.5")) - r1_v**2 * tau_v * z
        th4 = -mp.mpf(2) / 3 * r2_v * mp.power(z, mp.mpf("1.5")) - 2 * s2_v * mp.power(z, mp.mpf("0.5")) + r2_v**2 * tau_v * z
        return mp.diag([mp.exp(th1), mp.exp(th2), mp.exp(th3), mp.exp(th4)]) * A_inv * B_inv

    z_as = mp.mpf("400") * mp.exp(mp.j * mp.mpf("1.1"))
    Q_as = M_dec(z_as, r1_v, r2_v, s1_v, s2_v, tau_v) * P_as_inv(z_as)
    M1_num = z_as * (Q_as - mp.eye(4))
    assert abs(M1_num[0, 2] - mp.j * s1_v**2 / r1_v) < mp.mpf("1e-2")
    assert abs(M1_num[1, 3] - mp.j * s2_v**2 / r2_v) < mp.mpf("1e-2")
    assert abs(M1_num[0, 3]) < mp.mpf("1e-35")
    assert abs(M1_num[1, 2]) < mp.mpf("1e-35")
    # Also verify exact algebraic a_dec, at_dec: (2a + c^2)r1 = s1 -> a = (s1 - s1^4/r1)/(2 r1)
    # Wait: M1_dec(1,1) = (s1/r1 - (s1^2/r1)^2)/2 = a_dec! Check numerically too!
    a_dec_exact = (s1_v - s1_v**4 / r1_v) / (2 * r1_v)
    at_dec_exact = (s2_v - s2_v**4 / r2_v) / (2 * r2_v)
    assert abs(M1_num[0, 0] - a_dec_exact) < mp.mpf("1e-2")
    assert abs(M1_num[1, 1] + at_dec_exact) < mp.mpf("1e-2")
    print(
        f"    M1_dec(1,3)={mp.nstr(M1_num[0,2], 8)} (exact i*s1^2/r1={mp.nstr(mp.j*s1_v**2/r1_v, 8)}), "
        f"M1_dec(2,4)={mp.nstr(M1_num[1,3], 8)} (exact i*s2^2/r2={mp.nstr(mp.j*s2_v**2/r2_v, 8)})"
    )
    print("    PASSED.")


def check_symmetries():
    print("[4] Checking Schwarz reflection, symplectic inverse-transpose, z -> -z, and dilation symmetries...")
    J = build_dkz_jumps()
    S_conj = sp.diag(1, 1, -1, -1)
    K = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
    S_J = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]])

    A = (1 / sp.sqrt(2)) * sp.Matrix([
        [1, 0, -sp.I, 0], [0, 1, 0, sp.I], [-sp.I, 0, 1, 0], [0, sp.I, 0, 1]
    ])

    # 1. Schwarz reflection: z -> z_bar sends Gamma_k -> Gamma_{(10-k) mod 10} and swaps +/-
    # So jump of S_conj * conj(M(z_bar)) * S_conj on Gamma_{(10-k)%10} is S_conj * conj(J_k)^(-1) * S_conj
    for k in range(10):
        k_bar = (10 - k) % 10
        assert S_conj * mat_conj(J[k].inv()) * S_conj == J[k_bar], f"Schwarz jump failed at k={k}"
    assert mat_simplify(S_conj * mat_conj(A) * S_conj - A) == sp.zeros(4, 4)

    # 2. Symplectic inverse-transpose: M^(-T)(z; tau) = K^(-1) M(z; -tau) K
    # Jump of K M^(-T) K^(-1) on Gamma_k is K J_k^(-T) K^(-1) = J_k
    for k in range(10):
        assert K * (J[k].inv().T) * K.inv() == J[k], f"Symplectic jump failed at k={k}"
    assert mat_simplify(K * (A.inv().T) * K.inv() - A) == sp.zeros(4, 4)

    # 3. Inversion z -> -z: sends Gamma_k -> Gamma_{(k+5) mod 10} preserving +/-
    # Jump of S_J M(-z) S_J on Gamma_k is S_J J_{(k+5)%10} S_J = J_k
    for k in range(10):
        k_opp = (k + 5) % 10
        assert S_J * J[k_opp] * S_J == J[k], f"z -> -z jump failed at k={k}"
    assert mat_simplify(S_J * A * S_J - A) == sp.zeros(4, 4)

    # Check B(z) and Theta(z) transformations under z -> -z and dilation
    z = sp.Symbol("z", positive=True)
    r1, r2, s1, s2, tau, gam = sp.symbols("r1 r2 s1 s2 tau gam", positive=True)
    B_sym = sp.diag(z ** (-sp.Rational(1, 4)), z ** (-sp.Rational(1, 4)), z ** sp.Rational(1, 4), z ** sp.Rational(1, 4))
    assert S_J * B_sym * S_J == B_sym
    # Under dilation: z -> gam^2 z, (r1,r2,s1,s2,tau) -> (gam^3 r1, gam^3 r2, gam s1, gam s2, gam^(-4) tau)
    th1_scaled = (sp.Rational(2, 3) * (gam**3 * r1) * z ** sp.Rational(3, 2)
                  + 2 * (gam * s1) * z ** sp.Rational(1, 2)
                  - (gam**3 * r1)**2 * (gam**(-4) * tau) * z)
    th1_arg = (sp.Rational(2, 3) * r1 * (gam**2 * z) ** sp.Rational(3, 2)
               + 2 * s1 * (gam**2 * z) ** sp.Rational(1, 2)
               - r1**2 * tau * (gam**2 * z))
    assert sp.simplify(th1_scaled - th1_arg) == 0
    print("    PASSED.")


def check_lax_pair_and_zero_curvature():
    print("[5] Checking 4x4 Lax pair (U, V_1, V_2, W), M_1 identities, and exact P_II zero-curvature...")
    z = sp.Symbol("z")
    r1, r2 = sp.symbols("r1 r2", positive=True)
    s1, s2, tau = sp.symbols("s1 s2 tau", real=True)

    # General M1 structure (Delvaux 2013 eq. 6.1)
    a, at, b, bt, c, ct, d, dt, e, et, f, ft, al, alt, be, bet = sp.symbols(
        "a at b bt c ct d dt e et f ft al alt be bet"
    )
    M1 = sp.Matrix([
        [a, b, sp.I * c, sp.I * d],
        [-bt, -at, sp.I * dt, sp.I * ct],
        [sp.I * e, sp.I * ft, -al, bet],
        [sp.I * f, sp.I * et, -be, alt],
    ])

    # Derive leading bare derivative matrix U_bare = (d/dz (B A e^{-Theta})) (B A e^{-Theta})^(-1)
    # Note: d/dz (-theta_1) = r1*(-z)^(1/2) + s1*(-z)^(-1/2) + r1^2*tau
    #       d/dz (-theta_2) = -r2*z^(1/2) - s2*z^(-1/2) - r2^2*tau
    #       d/dz (-theta_3) = -r1*(-z)^(1/2) - s1*(-z)^(-1/2) + r1^2*tau
    #       d/dz (-theta_4) = r2*z^(1/2) + s2*z^(-1/2) - r2^2*tau
    # Conjugating diag(d/dz(-Theta)) by B(z)*A gives:
    # Block (1,3): A13 diag(X, -X) A13^(-1) = [[0, i X], [-i X, 0]] with X = r1(-z)^(1/2) + s1(-z)^(-1/2)
    # Then diag((-z)^(-1/4), (-z)^(1/4)) [[0, i X], [-i X, 0]] diag((-z)^(1/4), (-z)^(-1/4))
    #   = [[0, i(r1 + s1/(-z))], [-i(r1(-z) + s1), 0]] = [[0, i(r1 - s1/z)], [i(r1*z - s1), 0]]!
    # Block (2,4): A24 diag(-Y, Y) A24^(-1) = [[0, i Y], [-i Y, 0]] with Y = r2 z^(1/2) + s2 z^(-1/2)
    # Then diag(z^(-1/4), z^(1/4)) [[0, i Y], [-i Y, 0]] diag(z^(1/4), z^(-1/4))
    #   = [[0, i(r2 + s2/z)], [-i(r2*z + s2), 0]]!
    U_bare = sp.Matrix([
        [r1**2 * tau, 0, sp.I * (r1 - s1 / z), 0],
        [0, -r2**2 * tau, 0, sp.I * (r2 + s2 / z)],
        [sp.I * (r1 * z - s1), 0, r1**2 * tau, 0],
        [0, -sp.I * (r2 * z + s2), 0, -r2**2 * tau],
    ])
    U_lead = sp.Matrix([
        [r1**2 * tau, 0, sp.I * r1, 0],
        [0, -r2**2 * tau, 0, sp.I * r2],
        [sp.I * (r1 * z - s1), 0, r1**2 * tau, 0],
        [0, -sp.I * (r2 * z + s2), 0, -r2**2 * tau],
    ])
    A_comm = sp.I * r1 * E_mat(3, 1) - sp.I * r2 * E_mat(4, 2)
    U_raw = mat_simplify(U_lead + M1 * A_comm - A_comm * M1)

    # Check the z^(-1) upper-right block of (I + M1/z) U_bare (I - M1/z) vanishes -> algebraic constraints on a+al, at+alt
    # Expand (I + M1/z) U_bare (I - M1/z) to O(z^-1) using series:
    U_poly_exp = sp.expand((sp.eye(4) + M1 / z) * U_bare * (sp.eye(4) - M1 / z))
    # Collect z^(-1) coefficient of entries (1,3) and (2,4) (which do not involve M2 because [M2, A_comm] has 0 in (1,3),(2,4)!)
    # Wait: M2 * A_comm has nonzero entries in columns 1,2; A_comm * M2 has nonzero entries in rows 3,4.
    # So [M2, A_comm] has ZERO in the top-right 2x2 block! That's why (1,3),(1,4),(2,3),(2,4) of z^-1 give exact M1 identities!
    M2_check = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"m2_{i}{j}"))
    comm_M2 = M2_check * A_comm - A_comm * M2_check
    assert comm_M2[0, 2] == 0 and comm_M2[0, 3] == 0 and comm_M2[1, 2] == 0 and comm_M2[1, 3] == 0

    # Extract exact z^(-1) top-right block equations (note d/dz B * B^-1 = 1/(4z) diag(-1,-1,1,1) is diagonal, so 0 in top-right!)
    eq_13 = sp.simplify(sp.series(U_poly_exp[0, 2], z, sp.oo, 2).removeO().coeff(z, -1))
    eq_24 = sp.simplify(sp.series(U_poly_exp[1, 3], z, sp.oo, 2).removeO().coeff(z, -1))
    assert sp.simplify(eq_13 - sp.I * (r1 * (a + al + c**2) - r2 * d * dt - s1)) == 0
    assert sp.simplify(eq_24 - sp.I * (-r2 * (at + alt + ct**2) + r1 * d * dt + s2)) == 0

    # Substitute a+al and at+alt into U_raw -> Delvaux (2013) eq. (6.20)
    alg_subs = {
        a: -al - c**2 + (r2 / r1) * d * dt + s1 / r1,
        at: -alt - ct**2 + (r1 / r2) * d * dt + s2 / r2,
    }
    U_expected = sp.Matrix([
        [-r1 * c + r1**2 * tau, r2 * d, sp.I * r1, 0],
        [-r1 * dt, r2 * ct - r2**2 * tau, 0, sp.I * r2],
        [sp.I * (r1 * c**2 - r2 * d * dt - 2 * s1 + r1 * z), -sp.I * (r1 * b + r2 * bet), r1 * c + r1**2 * tau, r1 * d],
        [-sp.I * (r1 * be + r2 * bt), sp.I * (r2 * ct**2 - r1 * d * dt - 2 * s2 - r2 * z), -r2 * dt, -r2 * ct - r2**2 * tau],
    ])
    assert mat_simplify(U_raw.subs(alg_subs) - U_expected) == sp.zeros(4, 4)
    assert sp.simplify(U_expected.trace() - 2 * (r1**2 - r2**2) * tau) == 0

    # Build V1 (s1-deformation), V2 (s2-deformation), W (tau-deformation) from Delvaux (2013) eqs. (6.21)-(6.22)
    def V_mat(si1, si2):
        return 2 * sp.Matrix([
            [si1 * c, si2 * d, -sp.I * si1, 0],
            [si1 * dt, si2 * ct, 0, sp.I * si2],
            [sp.I * si1 * (-c**2 + (r2 / r1) * d * dt + s1 / r1 - z), sp.I * (si1 * b - si2 * bet), -si1 * c, -si1 * d],
            [sp.I * (si1 * be - si2 * bt), sp.I * si2 * (ct**2 - (r1 / r2) * d * dt - s2 / r2 - z), -si2 * dt, -si2 * ct],
        ])

    V1 = V_mat(1, 0)
    V2 = V_mat(0, 1)
    W = (r1**2 + r2**2) * sp.Matrix([
        [r1**2 / (r1**2 + r2**2) * z, -b, 0, -sp.I * d],
        [-bt, -r2**2 / (r1**2 + r2**2) * z, sp.I * dt, 0],
        [0, -sp.I * f, r1**2 / (r1**2 + r2**2) * z, -bet],
        [sp.I * ft, 0, -be, -r2**2 / (r1**2 + r2**2) * z],
    ])

    # Now substitute the exact Hastings-McLeod Painleve II parameterization (Delvaux 2013 Thm 6.2 / DKZ Thm 2.4)!
    # Treat C, sig, and D_sym as algebraic symbols with exact chain-rule derivatives so 4x4 zero-curvature is fast & exact.
    C = (r1**(-2) + r2**(-2)) ** sp.Rational(1, 3)
    logD_expr = sp.Rational(1, 3) * (r1**4 - r2**4) * tau**3 + 2 * (r2 * s2 - r1 * s1) * tau
    D_sym = sp.Symbol("D_sym", positive=True)
    sig_expr = C**(-1) * (2 * (s1 / r1 + s2 / r2) - (r1**2 + r2**2) * tau**2)

    sig = sp.Symbol("sig")
    q = sp.Function("q")(sig)
    qp = sp.diff(q, sig)
    qpp = sp.diff(q, sig, 2)
    u_ham = qp**2 - sig * q**2 - q**4
    # Verify u' = -q^2 under Painleve II: q'' = sig*q + 2*q^3
    pii_rule = {qpp: sig * q + 2 * q**3}
    assert sp.simplify(sp.diff(u_ham, sig).subs(pii_rule) + q**2) == 0

    d_expr = (r2 * C * D_sym) ** (-1) * q
    dt_expr = (r1 * C) ** (-1) * D_sym * q
    c_expr = (s1**2 - C**(-1) * u_ham) / r1
    ct_expr = (s2**2 - C**(-1) * u_ham) / r2
    b_expr = (ct_expr + tau * r2) * d_expr - (r2**2 * C**2 * D_sym) ** (-1) * qp
    bt_expr = (c_expr + tau * r1) * dt_expr - (r1**2 * C**2) ** (-1) * D_sym * qp
    be_expr = (ct_expr - tau * r2) * dt_expr - (r1 * r2 * C**2) ** (-1) * D_sym * qp
    bet_expr = (c_expr - tau * r1) * d_expr - (r1 * r2 * C**2 * D_sym) ** (-1) * qp

    def total_diff(expr, var):
        """Differentiate expr(s1, s2, tau, sig, D_sym) w.r.t. var using Painleve II & log D derivatives."""
        d_sig = sp.diff(sig_expr, var)
        d_D = D_sym * sp.diff(logD_expr, var)
        res = sp.diff(expr, var) + sp.diff(expr, sig) * d_sig + sp.diff(expr, D_sym) * d_D
        return res.subs(pii_rule)

    f_expr = (
        -(r2 / (r1**2 + r2**2)) * total_diff(d_expr, tau)
        + (-r1 * c_expr - r2 * ct_expr + (r1**2 + r2**2) * tau) * b_expr
        - r1 * d_expr**2 * dt_expr
        + r2 * ct_expr**2 * d_expr
        - 2 * s2 * d_expr
    ) / r1
    ft_expr = (
        -(r1 / (r1**2 + r2**2)) * total_diff(dt_expr, tau)
        + (-r1 * c_expr - r2 * ct_expr + (r1**2 + r2**2) * tau) * bt_expr
        - r2 * dt_expr**2 * d_expr
        + r1 * c_expr**2 * dt_expr
        - 2 * s1 * dt_expr
    ) / r2

    p2_subs = {
        c: c_expr, ct: ct_expr, d: d_expr, dt: dt_expr,
        b: b_expr, bt: bt_expr, be: be_expr, bet: bet_expr,
        f: f_expr, ft: ft_expr,
    }

    U_p2 = U_expected.subs(p2_subs)
    V1_p2 = V1.subs(p2_subs)
    V2_p2 = V2.subs(p2_subs)
    W_p2 = W.subs(p2_subs)

    def mat_total_diff(M, var):
        return sp.Matrix([[total_diff(e, var) for e in row] for row in M.tolist()])

    def mat_diff_z(M):
        return sp.Matrix([[sp.diff(e, z) for e in row] for row in M.tolist()])

    # Eliminate s1 in terms of sig, s2, tau so sig remains an independent symbol
    s1_from_sig = sp.Rational(1, 2) * r1 * (C * sig + (r1**2 + r2**2) * tau**2) - (r1 / r2) * s2
    C_sym = sp.Symbol("C_sym", positive=True)
    # Use C_sym^3 = (r1^2 + r2^2)/(r1^2 r2^2) to reduce fractional powers rapidly
    c_cube_rule = C_sym**3

    for name, var, Vmat in [("s1", s1, V1_p2), ("s2", s2, V2_p2), ("tau", tau, W_p2)]:
        ZC = mat_total_diff(U_p2, var) - mat_diff_z(Vmat) + U_p2 * Vmat - Vmat * U_p2
        ZC_sub = ZC.subs(s1, s1_from_sig)
        for i in range(4):
            for j in range(4):
                expr_ij = ZC_sub[i, j].subs(C, C_sym)
                num, _ = sp.fraction(sp.together(expr_ij))
                num_exp = sp.expand(num)
                # Reduce powers of C_sym^3 -> (r1^2 + r2^2)/(r1^2 r2^2)
                poly_c = sp.Poly(num_exp, C_sym)
                reduced = sum(
                    coeff * (((r1**2 + r2**2) / (r1**2 * r2**2)) ** (deg // 3)) * (C_sym ** (deg % 3))
                    for (deg,), coeff in poly_c.terms()
                )
                val = sp.cancel(reduced)
                assert val == 0, f"Zero-curvature ({name}) failed at ({i+1},{j+1}): {val}"
        print(f"    Zero-curvature [d_{name} U - d_z V_{name} + [U, V_{name}] = 0] verified identically (4x4).")

    # Also verify rank-2 derivative cancellation: V(u) - V(v) = -2i(u-v) * [[0,0],[Sigma,0]]
    u_var, v_var, si1, si2 = sp.symbols("u v si1 si2")
    Vs = V_mat(si1, si2)
    diff_V = mat_simplify(Vs.subs(z, u_var) - Vs.subs(z, v_var))
    expected_diff_V = -2 * sp.I * (u_var - v_var) * sp.Matrix([
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [si1, 0, 0, 0],
        [0, si2, 0, 0],
    ])
    assert mat_simplify(diff_V - expected_diff_V) == sp.zeros(4, 4)
    print("    Rank-2 kernel derivative identity V(u) - V(v) verified.")
    print("    PASSED.")


def main():
    check_jumps_cyclic_and_6ray()
    check_prefactor_branch_cuts_and_decay()
    check_decoupling_limit()
    check_symmetries()
    check_lax_pair_and_zero_curvature()
    print("ALL CHECKS PASSED FOR CHAPTER 17 (4x4 TACNODE PARAMETRIX).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
