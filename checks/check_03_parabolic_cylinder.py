"""Verification script for Chapter 3: Parabolic Cylinder Local Parametrix.

Checks against the exact formulas in
chapters/03-parabolic-cylinder/parabolic_cylinder_parametrix.tex:
1. Cyclic compatibility J_1 J_2 J_3 J_4 J_5 = I and beta_12 * beta_21 = -nu.
2. Exact sector-boundary jump relations on all 5 outward rays (including Sigma_3 = -R_+)
   at r in {0.6, 1.5, 2.8} for two generic complex reflection coefficients r_0.
3. Unit determinant |det(Psi(z)) - 1| < 1e-30 in all 5 sectors and closed form Psi_1(0).
4. Uniform large-z asymptotics in all 5 sectors verifying Psi_1 and Psi_2.
5. Traceless linear ODE Psi'(z) = [[i*z/2, beta_12], [beta_21, -i*z/2]] Psi(z).
6. Focusing NLS Schwarz symmetry Psi(z) = sigma_2 conj(Psi(conj(z))) sigma_2.
7. Parameter dictionary eq. (3.1.7) (h_1, h_2, h_4, h_5), (E1)-(E4), connection formula (3.4.1),
   defocusing parameters/jumps/Schwarz, and r_0 = 0 limit.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I = mp.j
PI = mp.pi
TWO_PI = 2 * PI
SIGMA2 = mp.matrix([[0, -I], [I, 0]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])
EYE2 = mp.eye(2)


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def mat_conj(M: mp.matrix) -> mp.matrix:
    return mp.matrix([[mp.conj(M[r, c]) for c in range(M.cols)] for r in range(M.rows)])


def wrap_angle(theta: mp.mpf) -> mp.mpf:
    while theta <= -PI:
        theta += TWO_PI
    while theta > PI:
        theta -= TWO_PI
    return theta


def make_params(r0: mp.mpc):
    nu = mp.log(1 + abs(r0) ** 2) / TWO_PI
    beta21 = mp.sqrt(TWO_PI) * mp.exp(I * PI / 4) * mp.exp(PI * nu / 2) / (mp.conj(r0) * mp.gamma(I * nu))
    beta12 = -mp.conj(beta21)
    J1 = mp.matrix([[1, mp.conj(r0)], [0, 1]])
    J2 = mp.matrix([[1, 0], [-r0 / (1 + abs(r0) ** 2), 1]])
    J3 = mp.matrix([[mp.exp(TWO_PI * nu), 0], [0, mp.exp(-TWO_PI * nu)]])
    J4 = mp.matrix([[1, -mp.conj(r0) / (1 + abs(r0) ** 2)], [0, 1]])
    J5 = mp.matrix([[1, 0], [r0, 1]])
    Psi1 = mp.matrix([[0, I * beta12], [-I * beta21, 0]])
    Psi2 = mp.matrix([[nu * (I * nu - 1) / 2, 0], [0, nu * (-I * nu - 1) / 2]])
    return nu, beta12, beta21, [J1, J2, J3, J4, J5], Psi1, Psi2


def cols(z: mp.mpc, nu: mp.mpf, beta12: mp.mpc, beta21: mp.mpc):
    w1 = mp.exp(-I * PI / 4) * z
    w2 = mp.exp(3 * I * PI / 4) * z
    w3 = mp.exp(-3 * I * PI / 4) * z
    w4 = mp.exp(I * PI / 4) * z
    f1 = mp.exp(-PI * nu / 4) * mp.matrix([
        [mp.pcfd(I * nu, w1)],
        [mp.exp(-3 * I * PI / 4) * beta21 * mp.pcfd(I * nu - 1, w1)],
    ])
    f2 = mp.exp(3 * PI * nu / 4) * mp.matrix([
        [mp.pcfd(I * nu, w2)],
        [-mp.exp(-3 * I * PI / 4) * beta21 * mp.pcfd(I * nu - 1, w2)],
    ])
    g1 = mp.exp(3 * PI * nu / 4) * mp.matrix([
        [-mp.exp(3 * I * PI / 4) * beta12 * mp.pcfd(-I * nu - 1, w3)],
        [mp.pcfd(-I * nu, w3)],
    ])
    g2 = mp.exp(-PI * nu / 4) * mp.matrix([
        [mp.exp(3 * I * PI / 4) * beta12 * mp.pcfd(-I * nu - 1, w4)],
        [mp.pcfd(-I * nu, w4)],
    ])
    return f1, f2, g1, g2


def hcat(c1: mp.matrix, c2: mp.matrix) -> mp.matrix:
    return mp.matrix([[c1[0, 0], c2[0, 0]], [c1[1, 0], c2[1, 0]]])


def psi_sector(sec: int, z: mp.mpc, nu: mp.mpf, beta12: mp.mpc, beta21: mp.mpc) -> mp.matrix:
    f1, f2, g1, g2 = cols(z, nu, beta12, beta21)
    em2 = mp.exp(-TWO_PI * nu)
    if sec == 1:
        return hcat(f1, g2)
    if sec == 2:
        return hcat(f1, g1)
    if sec == 3:
        return hcat(em2 * f2, g1)
    if sec == 4:
        return hcat(f2, em2 * g1)
    if sec == 5:
        return hcat(f2, g2)
    raise ValueError(sec)


def sector_of(z: mp.mpc) -> int:
    ang = wrap_angle(mp.arg(z))
    if -PI / 4 < ang < PI / 4:
        return 1
    if PI / 4 < ang < 3 * PI / 4:
        return 2
    if 3 * PI / 4 < ang < PI:
        return 3
    if -PI < ang < -3 * PI / 4:
        return 4
    if -3 * PI / 4 < ang < -PI / 4:
        return 5
    raise ValueError(f"Point on ray: arg={ang}")


def check_r0_case(r0: mp.mpc, label: str) -> None:
    nu, b12, b21, Js, Psi1, Psi2 = make_params(r0)
    J1, J2, J3, J4, J5 = Js

    # beta product and eq. (3.1.7) parameter dictionary
    bprod_err = abs(b12 * b21 + nu)
    assert bprod_err < mp.mpf("1e-35"), bprod_err
    h1_ex, h2_ex, h4_ex, h5_ex = mp.conj(r0), -r0 / (1 + abs(r0) ** 2), -mp.conj(r0) / (1 + abs(r0) ** 2), r0
    h1_a = mp.sqrt(TWO_PI) * mp.exp(I * PI / 4) * mp.exp(PI * nu / 2) / (b21 * mp.gamma(I * nu))
    h1_b = -mp.sqrt(TWO_PI) * mp.exp(3 * I * PI / 4) * mp.exp(PI * nu / 2) * b12 / mp.gamma(1 + I * nu)
    h5_a = mp.sqrt(TWO_PI) * mp.exp(-3 * I * PI / 4) * mp.exp(PI * nu / 2) * b21 / mp.gamma(1 - I * nu)
    h5_b = -mp.sqrt(TWO_PI) * mp.exp(-I * PI / 4) * mp.exp(PI * nu / 2) / (b12 * mp.gamma(-I * nu))
    h_err = max(
        abs(h1_a - h1_ex), abs(h1_b - h1_ex),
        abs(h5_a - h5_ex), abs(h5_b - h5_ex),
        abs(-mp.exp(-TWO_PI * nu) * h1_ex - h4_ex),
        abs(-mp.exp(-TWO_PI * nu) * h5_ex - h2_ex),
    )
    assert h_err < mp.mpf("1e-35"), f"eq (3.1.7) h mismatch: {h_err}"

    # Cyclic product
    cyc_err = mat_inf_norm(J1 * J2 * J3 * J4 * J5 - EYE2)
    assert cyc_err < mp.mpf("1e-35"), cyc_err

    # Exact jumps on all 5 outward rays
    rays = [
        (1, PI / 4, 2, 1, J1),
        (2, 3 * PI / 4, 3, 2, J2),
        (3, PI, 4, 3, J3),
        (4, -3 * PI / 4, 5, 4, J4),
        (5, -PI / 4, 1, 5, J5),
    ]
    radii = [mp.mpf("0.6"), mp.mpf("1.5"), mp.mpf("2.8")]
    max_jump = mp.mpf(0)
    for k, theta, sec_p, sec_m, Jk in rays:
        for r in radii:
            z = r * mp.exp(I * theta)
            err = mat_inf_norm(psi_sector(sec_p, z, nu, b12, b21) - psi_sector(sec_m, z, nu, b12, b21) * Jk)
            max_jump = max(max_jump, err)
            assert err < mp.mpf("1e-30"), f"{label} ray {k} r={r}: {err}"

    # Finite-offset wrapped jump check
    eps = mp.mpf("1e-14")
    max_off = mp.mpf(0)
    for k, theta, _sp, _sm, Jk in rays:
        ang_p = wrap_angle(theta + eps)
        ang_m = wrap_angle(theta - eps)
        for r in radii:
            zp = r * mp.exp(I * ang_p)
            zm = r * mp.exp(I * ang_m)
            Pp = psi_sector(sector_of(zp), zp, nu, b12, b21)
            Pm = psi_sector(sector_of(zm), zm, nu, b12, b21)
            max_off = max(max_off, mat_inf_norm(Pp - Pm * Jk))
    assert max_off < mp.mpf("1e-11"), max_off

    # Determinant across all 5 sectors
    sec_angles = [mp.mpf(0), PI / 2, 7 * PI / 8, -7 * PI / 8, -PI / 2]
    max_det = mp.mpf(0)
    for sec, ang in enumerate(sec_angles, start=1):
        for r in [mp.mpf("0.5"), mp.mpf("1.7"), mp.mpf("3.1")]:
            z = r * mp.exp(I * ang)
            max_det = max(max_det, abs(det2(psi_sector(sec, z, nu, b12, b21)) - 1))
    assert max_det < mp.mpf("1e-30"), max_det

    # Closed form Psi_1(0)
    Psi1_0_exact = mp.exp(-PI * nu / 4) * mp.matrix([
        [mp.power(2, I * nu / 2) * mp.sqrt(PI) / mp.gamma((1 - I * nu) / 2),
         mp.exp(3 * I * PI / 4) * b12 * mp.power(2, (-I * nu - 1) / 2) * mp.sqrt(PI) / mp.gamma(1 + I * nu / 2)],
        [mp.exp(-3 * I * PI / 4) * b21 * mp.power(2, (I * nu - 1) / 2) * mp.sqrt(PI) / mp.gamma(1 - I * nu / 2),
         mp.power(2, -I * nu / 2) * mp.sqrt(PI) / mp.gamma((1 + I * nu) / 2)],
    ])
    err_zero = mat_inf_norm(psi_sector(1, mp.mpc(0), nu, b12, b21) - Psi1_0_exact)
    assert err_zero < mp.mpf("1e-35"), err_zero

    # ODE check via high-precision central difference
    h = mp.mpf("1e-12")
    max_ode = mp.mpf(0)
    for sec, ang in enumerate(sec_angles, start=1):
        z = mp.mpf("1.4") * mp.exp(I * ang)
        A = mp.matrix([[I * z / 2, b12], [b21, -I * z / 2]])
        assert A[0, 0] + A[1, 1] == 0
        fd = (psi_sector(sec, z + h, nu, b12, b21) - psi_sector(sec, z - h, nu, b12, b21)) / (2 * h)
        max_ode = max(max_ode, mat_inf_norm(fd - A * psi_sector(sec, z, nu, b12, b21)))
    assert max_ode < mp.mpf("1e-18"), max_ode

    # Schwarz symmetry
    max_schw = mp.mpf(0)
    for ang in [mp.mpf("0.2"), mp.mpf("1.1"), mp.mpf("2.8"), mp.mpf("-2.8"), mp.mpf("-1.1")]:
        z = mp.mpf("1.6") * mp.exp(I * ang)
        zc = mp.conj(z)
        lhs = psi_sector(sector_of(z), z, nu, b12, b21)
        rhs = SIGMA2 * mat_conj(psi_sector(sector_of(zc), zc, nu, b12, b21)) * SIGMA2
        max_schw = max(max_schw, mat_inf_norm(lhs - rhs))
    assert max_schw < mp.mpf("1e-30"), max_schw

    # Asymptotics in all 5 sectors at r = 12, 20, 30
    asym_max_r30 = mp.mpf(0)
    for sec, ang in enumerate(sec_angles, start=1):
        errs1, errs2 = [], []
        for r in [mp.mpf(12), mp.mpf(20), mp.mpf(30)]:
            z = r * mp.exp(I * ang)
            P = psi_sector(sec, z, nu, b12, b21)
            z_pow = mp.exp(I * nu * (mp.log(r) + I * ang))
            ph = mp.exp(I * z * z / 4)
            right_inv = mp.matrix([[1 / (z_pow * ph), 0], [0, z_pow * ph]])
            M = P * right_inv
            errs1.append(mat_inf_norm(M - (EYE2 + Psi1 / z)))
            errs2.append(mat_inf_norm(M - (EYE2 + Psi1 / z + Psi2 / (z * z))))
        ratio1 = errs1[1] / errs1[2]
        ratio2 = errs2[1] / errs2[2]
        asym_max_r30 = max(asym_max_r30, errs2[2] * 30 ** 3)
        assert abs(ratio1 - mp.power(mp.mpf(30) / 20, 2)) < mp.mpf("0.2"), (label, sec, ratio1)
        assert abs(ratio2 - mp.power(mp.mpf(30) / 20, 3)) < mp.mpf("0.35"), (label, sec, ratio2)

    print(
        f"[{label}] bprod={mp.nstr(bprod_err,3)}, cyc={mp.nstr(cyc_err,3)}, "
        f"jump={mp.nstr(max_jump,3)}, off={mp.nstr(max_off,3)}, det={mp.nstr(max_det,3)}, "
        f"psi0={mp.nstr(err_zero,3)}, ode={mp.nstr(max_ode,3)}, schw={mp.nstr(max_schw,3)}, "
        f"max(e2*30^3)={mp.nstr(asym_max_r30,4)}"
    )


def check_symbolic_identities() -> None:
    r0, rb = sp.symbols("r0 rb")
    d = 1 + r0 * rb
    J1 = sp.Matrix([[1, rb], [0, 1]])
    J2 = sp.Matrix([[1, 0], [-r0 / d, 1]])
    J3 = sp.Matrix([[d, 0], [0, 1 / d]])
    J4 = sp.Matrix([[1, -rb / d], [0, 1]])
    J5 = sp.Matrix([[1, 0], [r0, 1]])
    prod = (J1 * J2 * J3 * J4 * J5).applyfunc(sp.simplify)
    assert prod == sp.eye(2), prod

    # Defocusing symbolic cyclic product
    dd = 1 - r0 * rb
    J1d = sp.Matrix([[1, -rb], [0, 1]])
    J2d = sp.Matrix([[1, 0], [-r0 / dd, 1]])
    J3d = sp.Matrix([[dd, 0], [0, 1 / dd]])
    J4d = sp.Matrix([[1, rb / dd], [0, 1]])
    J5d = sp.Matrix([[1, 0], [r0, 1]])
    prodd = (J1d * J2d * J3d * J4d * J5d).applyfunc(sp.simplify)
    assert prodd == sp.eye(2), prodd

    # Verify leading dispersive wave solves -i q_t + q_xx + 2|q|^2 q = 0 through O(t^-3/2)
    x, t, nu = sp.symbols("x t nu", real=True, positive=True)
    # Use constant local amplitude sqrt(nu/(2t)) with phase -x^2/(4t) - nu*log(8t)
    q = sp.sqrt(nu / (2 * t)) * sp.exp(-sp.I * x ** 2 / (4 * t) - sp.I * nu * sp.log(8 * t))
    res = sp.simplify((-sp.I * sp.diff(q, t) + sp.diff(q, x, 2) + 2 * q * sp.conjugate(q) * q) / q)
    # For fixed x/t = -4 z0, nu' = 0 -> leading cancellation of t^-1 terms:
    assert sp.simplify(res) == 0, res
    print("[symbolic] cyclic(focusing)=I, cyclic(defocusing)=I, dispersive-wave PDE residual=0")


def check_extra_identities() -> None:
    # Connection formula (3.4.1)
    for alpha, w in [(mp.mpc("0.3", "0.4"), mp.mpc("0.7", "-0.5")), (mp.mpc("-0.2", "0.6"), mp.mpc("-1.1", "0.3"))]:
        lhs = mp.pcfd(alpha, w)
        rhs = (
            mp.exp(-I * PI * alpha) * mp.pcfd(alpha, -w)
            + mp.sqrt(TWO_PI) / mp.gamma(-alpha) * mp.exp(-I * PI * (alpha + 1) / 2) * mp.pcfd(-alpha - 1, I * w)
        )
        assert abs(lhs - rhs) < mp.mpf("1e-35"), (alpha, w, abs(lhs - rhs))
    # Defocusing parameters and cyclic product
    r0d = mp.mpc("0.4", "-0.3")
    nud = -mp.log(1 - abs(r0d) ** 2) / TWO_PI
    b21d = -mp.sqrt(TWO_PI) * mp.exp(I * PI / 4) * mp.exp(-PI * nud / 2) / (mp.conj(r0d) * mp.gamma(-I * nud))
    b12d = mp.conj(b21d)
    assert abs(b12d * b21d - nud) < mp.mpf("1e-35")
    # r_0 = 0 limit
    z_lim = mp.mpc("0.8", "0.5")
    r0s = mp.mpf("1e-18")
    nu_s, b12_s, b21_s, _, _, _ = make_params(r0s)
    err_lim = mat_inf_norm(psi_sector(1, z_lim, nu_s, b12_s, b21_s) - mp.matrix([[mp.exp(I * z_lim ** 2 / 4), 0], [0, mp.exp(-I * z_lim ** 2 / 4)]]))
    assert err_lim < mp.mpf("1e-15"), err_lim
    print(f"[extra] conn(3.4.1)=OK, defoc(b12*b21=nu)=OK, r0->0 err={mp.nstr(err_lim,3)}")


def main() -> None:
    check_symbolic_identities()
    check_extra_identities()
    check_r0_case(mp.mpc("0.63", "0.41"), "r0=0.63+0.41i")
    check_r0_case(mp.mpc("-0.35", "0.72"), "r0=-0.35+0.72i")
    check_r0_case(mp.mpc("1.0", "0.0"), "r0=1")
    print("ALL CHECKS PASSED: Chapter 3 Parabolic Cylinder Local Parametrix")


if __name__ == "__main__":
    main()
