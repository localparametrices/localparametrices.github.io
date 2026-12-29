"""High-precision verification script for Chapter 2: Bessel Local Parametrix.

Verifies the explicit outward-ray Bessel parametrix Psi(zeta; alpha) for
alpha in {0.37, -0.42, 0, 2} using mpmath at 35 decimal digits:
  1. Classical inverse relation J_k * J_k_cl = I and cyclic monodromy J1*J2*J3.
  2. Sector-to-sector jump identities on Sigma_1, Sigma_2, Sigma_3 (both exact
     boundary evaluation and +/-1e-10 finite-offset continuity).
  3. Unit determinant det(Psi) = 1 across all three sectors.
  4. Schwarz reflection symmetry Psi(conj(z)) = sigma_3 conj(Psi(z)) sigma_3.
  5. Uniform large-zeta asymptotic expansion including Psi_1(alpha) and Psi_2(alpha)
     across all three sectors at r = 25, 100, 400.
  6. Left-gauge shift identity and normalized left-factored asymptotic Psi^norm.
  7. Traceless first-order matrix ODE Psi'(zeta) = A(zeta) Psi(zeta).
  8. Analyticity across (-1, 1) of the Jacobi gluing prefactor E_0(z).

Exits with code 0 only when all assertions pass.
"""

import mpmath as mp

mp.mp.dps = 35

I_UNIT = mp.mpc(0, 1)
PI = mp.pi
S3 = mp.matrix([[1, 0], [0, -1]])
EYE = mp.eye(2)
M0 = (1 / mp.sqrt(2)) * mp.matrix([[1, I_UNIT], [I_UNIT, 1]])
M0_INV = (1 / mp.sqrt(2)) * mp.matrix([[1, -I_UNIT], [-I_UNIT, 1]])


def det2(M):
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def inv2(M):
    d = det2(M)
    return mp.matrix([[M[1, 1] / d, -M[0, 1] / d], [-M[1, 0] / d, M[0, 0] / d]])


def max_norm(M):
    return max(abs(M[i, j]) for i in range(2) for j in range(2))


def conj2(M):
    return mp.matrix([[mp.conj(M[i, j]) for j in range(2)] for i in range(2)])


def diag_exp_s3(x):
    return mp.matrix([[mp.exp(x), 0], [0, mp.exp(-x)]])


def dI(alpha, w):
    return mp.besseli(alpha + 1, w) + (alpha / w) * mp.besseli(alpha, w)


def dK(alpha, w):
    return -mp.besselk(alpha + 1, w) + (alpha / w) * mp.besselk(alpha, w)


def dH1(alpha, u):
    return -mp.hankel1(alpha + 1, u) + (alpha / u) * mp.hankel1(alpha, u)


def dH2(alpha, u):
    return -mp.hankel2(alpha + 1, u) + (alpha / u) * mp.hankel2(alpha, u)


def psi1_formula(z, alpha):
    sz = mp.sqrt(z)
    w = 2 * sz
    return mp.matrix([
        [mp.besseli(alpha, w), (I_UNIT / PI) * mp.besselk(alpha, w)],
        [2 * PI * I_UNIT * sz * dI(alpha, w), -2 * sz * dK(alpha, w)],
    ])


def psi2_formula(z, alpha):
    smz = mp.sqrt(-z)
    u = 2 * smz
    base = mp.matrix([
        [mp.mpf("0.5") * mp.hankel1(alpha, u), mp.mpf("0.5") * mp.hankel2(alpha, u)],
        [PI * I_UNIT * smz * dH1(alpha, u), PI * I_UNIT * smz * dH2(alpha, u)],
    ])
    return base * diag_exp_s3(I_UNIT * PI * alpha / 2)


def psi3_formula(z, alpha):
    smz = mp.sqrt(-z)
    u = 2 * smz
    base = mp.matrix([
        [mp.mpf("0.5") * mp.hankel2(alpha, u), -mp.mpf("0.5") * mp.hankel1(alpha, u)],
        [PI * I_UNIT * smz * dH2(alpha, u), -PI * I_UNIT * smz * dH1(alpha, u)],
    ])
    return base * diag_exp_s3(-I_UNIT * PI * alpha / 2)


def psi_sector(z, alpha):
    th = mp.arg(z)
    two_pi_3 = 2 * PI / 3
    if -two_pi_3 < th < two_pi_3:
        return psi1_formula(z, alpha)
    if th > two_pi_3:
        return psi2_formula(z, alpha)
    return psi3_formula(z, alpha)


def sector_fn_for_angle(th):
    two_pi_3 = 2 * PI / 3
    if -two_pi_3 < th < two_pi_3:
        return psi1_formula
    if th > two_pi_3:
        return psi2_formula
    return psi3_formula


def jump_matrices(alpha):
    ep = mp.exp(I_UNIT * PI * alpha)
    em = mp.exp(-I_UNIT * PI * alpha)
    J1 = mp.matrix([[1, 0], [-ep, 1]])
    J2 = mp.matrix([[0, -1], [1, 0]])
    J3 = mp.matrix([[1, 0], [-em, 1]])
    return J1, J2, J3


def jump_matrices_classical(alpha):
    ep = mp.exp(I_UNIT * PI * alpha)
    em = mp.exp(-I_UNIT * PI * alpha)
    J1c = mp.matrix([[1, 0], [ep, 1]])
    J2c = mp.matrix([[0, 1], [-1, 0]])
    J3c = mp.matrix([[1, 0], [em, 1]])
    return J1c, J2c, J3c


def pre_mat(z):
    fac = mp.sqrt(2 * PI * mp.sqrt(z))
    return mp.matrix([[1 / fac, 0], [0, fac]]) * M0


def Psi1_mat(alpha):
    a2 = alpha * alpha
    return mp.matrix([
        [-(4 * a2 + 1), -2 * I_UNIT],
        [-2 * I_UNIT, 4 * a2 + 1],
    ]) / 16


def Psi2_mat(alpha):
    a2 = alpha * alpha
    a4 = a2 * a2
    diag = 16 * a4 + 8 * a2 - 3
    off = 12 * I_UNIT * (4 * a2 - 1)
    return mp.matrix([[diag, -off], [off, diag]]) / 512


def A_ode(z, alpha):
    return mp.matrix([
        [0, 1 / (2 * PI * I_UNIT * z)],
        [2 * PI * I_UNIT * (1 + alpha * alpha / (4 * z)), 0],
    ])


def main():
    alphas = [mp.mpf("0.37"), mp.mpf("-0.42"), mp.mpf("0"), mp.mpf("2")]
    radii_jump = [mp.mpf("0.4"), mp.mpf("1.2"), mp.mpf("3.0")]
    radii_asym = [mp.mpf("25"), mp.mpf("100"), mp.mpf("400")]
    sector_angles = [mp.mpf("0"), PI / 2, 5 * PI / 6, -5 * PI / 6]
    eps = mp.mpf("1e-10")

    tol_exact = mp.mpf("1e-25")
    tol_ode = mp.mpf("1e-20")
    tol_off = mp.mpf("1e-7")

    for alpha in alphas:
        print(f"=== Testing alpha = {mp.nstr(alpha, 6)} ===")
        J1, J2, J3 = jump_matrices(alpha)
        J1c, J2c, J3c = jump_matrices_classical(alpha)

        for k, (Jo, Jc) in enumerate([(J1, J1c), (J2, J2c), (J3, J3c)], start=1):
            err_inv = max_norm(Jo * Jc - EYE)
            assert err_inv < tol_exact, f"J{k} * J{k}_cl != I: {err_inv}"
            assert abs(det2(Jo) - 1) < tol_exact, f"det(J{k}) != 1"

        mono = J1 * J2 * J3
        mono_exp = mp.matrix([
            [mp.exp(-I_UNIT * PI * alpha), -1],
            [0, mp.exp(I_UNIT * PI * alpha)],
        ])
        mono_inv_exp = mp.matrix([
            [mp.exp(I_UNIT * PI * alpha), 1],
            [0, mp.exp(-I_UNIT * PI * alpha)],
        ])
        assert max_norm(mono - mono_exp) < tol_exact, f"Monodromy mismatch: {mono - mono_exp}"
        assert max_norm(inv2(mono) - mono_inv_exp) < tol_exact
        print("  PASS: J_k * J_k_cl = I and cyclic monodromy J1*J2*J3")

        max_j1 = max_j2 = max_j3 = mp.mpf("0")
        max_off1 = max_off2 = max_off3 = mp.mpf("0")
        for r in radii_jump:
            z1 = r * mp.exp(I_UNIT * 2 * PI / 3)
            z2 = -r
            z3 = r * mp.exp(-I_UNIT * 2 * PI / 3)

            max_j1 = max(max_j1, max_norm(psi2_formula(z1, alpha) - psi1_formula(z1, alpha) * J1))
            max_j2 = max(max_j2, max_norm(psi3_formula(z2, alpha) - psi2_formula(z2, alpha) * J2))
            max_j3 = max(max_j3, max_norm(psi1_formula(z3, alpha) - psi3_formula(z3, alpha) * J3))

            z1p = r * mp.exp(I_UNIT * (2 * PI / 3 + eps))
            z1m = r * mp.exp(I_UNIT * (2 * PI / 3 - eps))
            z2p = r * mp.exp(I_UNIT * (-PI + eps))
            z2m = r * mp.exp(I_UNIT * (PI - eps))
            z3p = r * mp.exp(I_UNIT * (-2 * PI / 3 + eps))
            z3m = r * mp.exp(I_UNIT * (-2 * PI / 3 - eps))

            max_off1 = max(max_off1, max_norm(psi_sector(z1p, alpha) - psi_sector(z1m, alpha) * J1))
            max_off2 = max(max_off2, max_norm(psi_sector(z2p, alpha) - psi_sector(z2m, alpha) * J2))
            max_off3 = max(max_off3, max_norm(psi_sector(z3p, alpha) - psi_sector(z3m, alpha) * J3))

        assert max(max_j1, max_j2, max_j3) < tol_exact, (
            f"Exact jump error too large: {max_j1}, {max_j2}, {max_j3}"
        )
        assert max(max_off1, max_off2, max_off3) < tol_off, (
            f"Finite-offset jump error too large: {max_off1}, {max_off2}, {max_off3}"
        )
        print(
            f"  PASS: exact jumps max=({mp.nstr(max_j1, 3)}, {mp.nstr(max_j2, 3)}, "
            f"{mp.nstr(max_j3, 3)}), offset=({mp.nstr(max_off1, 3)}, "
            f"{mp.nstr(max_off2, 3)}, {mp.nstr(max_off3, 3)})"
        )

        max_det = mp.mpf("0")
        max_sym = mp.mpf("0")
        for r in radii_jump:
            for th in sector_angles:
                z = r * mp.exp(I_UNIT * th)
                P = psi_sector(z, alpha)
                max_det = max(max_det, abs(det2(P) - 1))
                Pbar = psi_sector(mp.conj(z), alpha)
                max_sym = max(max_sym, max_norm(Pbar - S3 * conj2(P) * S3))
        assert max_det < tol_exact, f"Determinant error: {max_det}"
        assert max_sym < tol_exact, f"Schwarz symmetry error: {max_sym}"
        print(f"  PASS: max |det-1| = {mp.nstr(max_det, 3)}, max Schwarz err = {mp.nstr(max_sym, 3)}")

        P1 = Psi1_mat(alpha)
        P2 = Psi2_mat(alpha)
        p2_norm = max_norm(P2)
        for th in sector_angles:
            err1_list = []
            err2_list = []
            for r in radii_asym:
                z = r * mp.exp(I_UNIT * th)
                sz = mp.sqrt(z)
                R = inv2(pre_mat(z)) * psi_sector(z, alpha) * diag_exp_s3(-2 * sz)
                err1_list.append(max_norm(R - EYE - P1 / sz))
                err2_list.append(max_norm(R - EYE - P1 / sz - P2 / z))
            ratio1_a = err1_list[0] / err1_list[1]
            ratio1_b = err1_list[1] / err1_list[2]
            assert 3.5 < ratio1_a < 4.5 and 3.5 < ratio1_b < 4.5, (
                f"Unexpected O(1/r) ratio at th={mp.nstr(th, 4)}: {ratio1_a}, {ratio1_b}"
            )
            rel_p2 = abs(radii_asym[2] * err1_list[2] - p2_norm) / p2_norm
            assert rel_p2 < mp.mpf("0.05"), (
                f"r*err1 at r=400 deviates from ||Psi_2||: rel={rel_p2}"
            )
            ratio2_a = err2_list[0] / err2_list[1]
            ratio2_b = err2_list[1] / err2_list[2]
            assert 6.5 < ratio2_a < 9.0 and 6.5 < ratio2_b < 9.0, (
                f"Unexpected O(r^-3/2) ratio at th={mp.nstr(th, 4)}: {ratio2_a}, {ratio2_b}"
            )
        print("  PASS: uniform asymptotics (leading, Psi_1, Psi_2) in all 3 sectors")

        c_test = mp.mpc("0.7", "-1.3")
        z_g = mp.mpf("100") * mp.exp(I_UNIT * PI / 4)
        lhs_g = M0_INV * mp.matrix([
            [mp.sqrt(2 * PI * mp.sqrt(z_g)), 0],
            [0, 1 / mp.sqrt(2 * PI * mp.sqrt(z_g))],
        ]) * mp.matrix([[1, 0], [c_test, 1]]) * mp.matrix([
            [1 / mp.sqrt(2 * PI * mp.sqrt(z_g)), 0],
            [0, mp.sqrt(2 * PI * mp.sqrt(z_g))],
        ]) * M0
        rhs_g = EYE + (c_test / (4 * PI * mp.sqrt(z_g))) * mp.matrix([[-I_UNIT, 1], [1, I_UNIT]])
        assert max_norm(lhs_g - rhs_g) < tol_exact

        c_star = I_UNIT * PI * (4 * alpha * alpha + 3) / 8
        G_star = mp.matrix([[1, 0], [c_star, 1]])
        err_norm = []
        for r in radii_asym:
            z = r * mp.exp(I_UNIT * 5 * PI / 6)
            sz = mp.sqrt(z)
            Q_norm = G_star * psi_sector(z, alpha) * diag_exp_s3(-2 * sz) * inv2(pre_mat(z))
            err_norm.append(max_norm(Q_norm - EYE))
        assert 3.5 < (err_norm[0] / err_norm[1]) < 4.5
        assert 3.5 < (err_norm[1] / err_norm[2]) < 4.5
        print("  PASS: left-gauge shift and Psi^norm = (I + O(1/z)) pre(z) exp(2 sqrt(z) s3)")

        max_ode = mp.mpf("0")
        for r in radii_jump:
            for th in sector_angles:
                z = r * mp.exp(I_UNIT * th)
                fn = sector_fn_for_angle(th)
                A = A_ode(z, alpha)
                assert abs(A[0, 0] + A[1, 1]) == 0
                dPsi = mp.matrix([
                    [mp.diff(lambda t: fn(t, alpha)[i, j], z) for j in range(2)]
                    for i in range(2)
                ])
                max_ode = max(max_ode, max_norm(dPsi - A * fn(z, alpha)))
        assert max_ode < tol_ode, f"ODE error too large: {max_ode}"
        print(f"  PASS: traceless ODE max err = {mp.nstr(max_ode, 3)}")

    # 8. Analyticity across (-1, 1) of Jacobi outer-parametrix prefactor E_0(z)
    def E0_jacobi(z):
        aJ = ((z - 1) / (z + 1)) ** mp.mpf("0.25")
        Ninf = mp.mpf("0.5") * mp.matrix([
            [aJ + 1 / aJ, -I_UNIT * (aJ - 1 / aJ)],
            [I_UNIT * (aJ - 1 / aJ), aJ + 1 / aJ],
        ])
        phiJ = z + mp.sqrt(z - 1) * mp.sqrt(z + 1)
        fJ = mp.mpf("0.25") * mp.log(phiJ) ** 2
        f4 = fJ ** mp.mpf("0.25")
        return Ninf * M0_INV * mp.matrix([[f4, 0], [0, 1 / f4]])

    e0_jump = max_norm(E0_jacobi(mp.mpf("0.5") + I_UNIT * eps) - E0_jacobi(mp.mpf("0.5") - I_UNIT * eps))
    e0_det = abs(det2(E0_jacobi(mp.mpf("0.5") + mp.mpf("0.3") * I_UNIT)) - 1)
    assert e0_jump < mp.mpf("1e-8"), f"E_0 jump across (-1,1): {e0_jump}"
    assert e0_det < tol_exact, f"det(E_0) != 1: {e0_det}"
    print(f"PASS: Jacobi gluing prefactor E_0 jump={mp.nstr(e0_jump, 3)}, |det-1|={mp.nstr(e0_det, 3)}")

    print("ALL BESSEL PARAMETRIX CHECKS PASSED.")


if __name__ == "__main__":
    main()
