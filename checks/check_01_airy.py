"""Verification script for Chapter 1 (folder 01-airy): Airy Local Parametrix.

Checks against the exact formulas in chapters/01-airy/index.html:
1. Airy connection identity and Wronskian W(y0, y1) = i/(2*pi).
2. Exact sector-boundary jump relations on all four outward rays (r in {0.5, 1.3, 2.7}).
3. Finite-offset continuity / angle-wrapping jump checks across all four rays (eps = 1e-14).
4. Unit determinant |det(Psi(z)) - 1| < 1e-25 in all four sectors.
5. Cyclic compatibility J_1 J_2 J_3 J_4 = I.
6. Large-z asymptotic expansion in all four sectors (and angles near Sigma_3),
   verifying leading matrix N_Airy, Psi_1, Psi_2, and left-factored form.
7. Traceless first-order matrix ODE Psi'(z) = [[0, i], [-i*z, 0]] Psi(z)
   (both exact derivative and central finite difference).
8. Schwarz reflection symmetry Psi(z) = sigma_3 conj(Psi(conj(z))) sigma_3.
9. Local gluing checks: analyticity of E(z) across (-1, 0) and O(N^-1)/O(N^-2)
   matching of P^(b)(z) P^(inf)(z)^-1 at z = exp(i*pi/4).
"""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 45

I = mp.j
PI = mp.pi
TWO_PI = 2 * PI
HALF = mp.mpf(1) / 2
QUARTER = mp.mpf(1) / 4
TWO_THIRDS = mp.mpf(2) / 3
THREE_HALVES = mp.mpf(3) / 2

OMEGA = mp.exp(TWO_PI * I / 3)
OMEGA2 = mp.exp(-TWO_PI * I / 3)
SQRT2PI = mp.sqrt(TWO_PI)
INV_SQRT2 = 1 / mp.sqrt(2)

SIGMA3 = mp.matrix([[1, 0], [0, -1]])
EYE2 = mp.eye(2)

N_AIRY = INV_SQRT2 * mp.matrix([[1, I], [I, 1]])
N_AIRY_INV = INV_SQRT2 * mp.matrix([[1, -I], [-I, 1]])

J1 = mp.matrix([[1, 1], [0, 1]])
J2 = mp.matrix([[1, 0], [-1, 1]])
J3 = mp.matrix([[0, -1], [1, 0]])
J4 = mp.matrix([[1, 0], [-1, 1]])

PSI1 = mp.matrix([
    [mp.mpf(1) / 48, I / 8],
    [I / 8, -mp.mpf(1) / 48],
])
PSI2 = mp.matrix([
    [-mp.mpf(35) / 4608, 35 * I / 384],
    [-35 * I / 384, -mp.mpf(35) / 4608],
])


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def inv2(M: mp.matrix) -> mp.matrix:
    d = det2(M)
    return mp.matrix([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]]) / d


def mat_conj(M: mp.matrix) -> mp.matrix:
    return mp.matrix([[mp.conj(M[r, c]) for c in range(M.cols)] for r in range(M.rows)])


def wrap_angle(theta: mp.mpf) -> mp.mpf:
    while theta <= -PI:
        theta += TWO_PI
    while theta > PI:
        theta -= TWO_PI
    return theta


def diag_exp_sigma3(w: mp.mpc) -> mp.matrix:
    return mp.matrix([[mp.exp(w), 0], [0, mp.exp(-w)]])


def pow_principal(z: mp.mpc, alpha: mp.mpf) -> mp.mpc:
    return mp.exp(alpha * mp.log(z))


def y_funcs(z: mp.mpc):
    y0 = mp.airyai(z)
    y1 = OMEGA * mp.airyai(OMEGA * z)
    y2 = OMEGA2 * mp.airyai(OMEGA2 * z)
    dy0 = mp.airyai(z, derivative=1)
    dy1 = OMEGA2 * mp.airyai(OMEGA * z, derivative=1)
    dy2 = OMEGA * mp.airyai(OMEGA2 * z, derivative=1)
    return y0, y1, y2, dy0, dy1, dy2


def psi_sector(sector: int, z: mp.mpc) -> mp.matrix:
    y0, y1, y2, dy0, dy1, dy2 = y_funcs(z)
    if sector == 1:
        return SQRT2PI * mp.matrix([[y0, -y2], [-I * dy0, I * dy2]])
    if sector == 2:
        return SQRT2PI * mp.matrix([[-y1, -y2], [I * dy1, I * dy2]])
    if sector == 3:
        return SQRT2PI * mp.matrix([[-y2, y1], [I * dy2, -I * dy1]])
    if sector == 4:
        return SQRT2PI * mp.matrix([[y0, y1], [-I * dy0, -I * dy1]])
    raise ValueError(f"Invalid sector: {sector}")


def psi_sector_deriv(sector: int, z: mp.mpc) -> mp.matrix:
    y0, y1, y2, dy0, dy1, dy2 = y_funcs(z)
    ddy0, ddy1, ddy2 = z * y0, z * y1, z * y2
    if sector == 1:
        return SQRT2PI * mp.matrix([[dy0, -dy2], [-I * ddy0, I * ddy2]])
    if sector == 2:
        return SQRT2PI * mp.matrix([[-dy1, -dy2], [I * ddy1, I * ddy2]])
    if sector == 3:
        return SQRT2PI * mp.matrix([[-dy2, dy1], [I * ddy2, -I * ddy1]])
    if sector == 4:
        return SQRT2PI * mp.matrix([[dy0, dy1], [-I * ddy0, -I * ddy1]])
    raise ValueError(f"Invalid sector: {sector}")


def sector_of(z: mp.mpc) -> int:
    ang = wrap_angle(mp.arg(z))
    if 0 < ang < TWO_PI / 3:
        return 1
    if TWO_PI / 3 < ang < PI:
        return 2
    if -PI < ang < -TWO_PI / 3:
        return 3
    if -TWO_PI / 3 < ang < 0:
        return 4
    raise ValueError(f"Point lies on a jump ray: z={z}, arg={ang}")


def psi(z: mp.mpc) -> mp.matrix:
    return psi_sector(sector_of(z), z)


def check_connection_and_wronskian() -> None:
    pts = [mp.mpc("0.3", "0.2"), mp.mpc("-1.1", "0.7"), mp.mpc("2.5", "-1.3")]
    max_sum = mp.mpf(0)
    max_dsum = mp.mpf(0)
    max_w = mp.mpf(0)
    for z in pts:
        y0, y1, y2, dy0, dy1, dy2 = y_funcs(z)
        max_sum = max(max_sum, abs(y0 + y1 + y2))
        max_dsum = max(max_dsum, abs(dy0 + dy1 + dy2))
        w01 = y0 * dy1 - dy0 * y1
        max_w = max(max_w, abs(w01 - I / TWO_PI))
    print(f"[conn/W] max|y0+y1+y2|={mp.nstr(max_sum, 4)}, "
          f"max|dy0+dy1+dy2|={mp.nstr(max_dsum, 4)}, "
          f"max|W(y0,y1)-i/(2pi)|={mp.nstr(max_w, 4)}")
    assert max_sum < mp.mpf("1e-35")
    assert max_dsum < mp.mpf("1e-35")
    assert max_w < mp.mpf("1e-35")


def check_cyclic_product() -> None:
    err = mat_inf_norm(J1 * J2 * J3 * J4 - EYE2)
    print(f"[cyclic] ||J1*J2*J3*J4 - I||_inf = {mp.nstr(err, 4)}")
    assert err < mp.mpf("1e-35")


def check_jumps() -> None:
    radii = [mp.mpf("0.5"), mp.mpf("1.3"), mp.mpf("2.7")]
    rays = [
        (1, mp.mpf(0), 1, 4, J1),
        (2, TWO_PI / 3, 2, 1, J2),
        (3, PI, 3, 2, J3),
        (4, -TWO_PI / 3, 4, 3, J4),
    ]
    max_exact = mp.mpf(0)
    for k, theta, sec_p, sec_m, Jk in rays:
        for r in radii:
            z = r if k == 1 else (r * OMEGA if k == 2 else (-r if k == 3 else r * OMEGA2))
            err = mat_inf_norm(psi_sector(sec_p, z) - psi_sector(sec_m, z) * Jk)
            max_exact = max(max_exact, err)
            assert err < mp.mpf("1e-25"), f"Exact jump failed on Sigma_{k} at r={r}: {err}"

    eps = mp.mpf("1e-14")
    max_offset = mp.mpf(0)
    for k, theta, _sec_p, _sec_m, Jk in rays:
        ang_p = wrap_angle(theta + eps)
        ang_m = wrap_angle(theta - eps)
        for r in radii:
            zp = r * mp.exp(I * ang_p)
            zm = r * mp.exp(I * ang_m)
            err = mat_inf_norm(psi(zp) - psi(zm) * Jk)
            max_offset = max(max_offset, err)
            assert err < mp.mpf("1e-11"), f"Offset jump failed on Sigma_{k} at r={r}: {err}"

    print(f"[jumps] max_exact={mp.nstr(max_exact, 4)}, max_offset(eps=1e-14)={mp.nstr(max_offset, 4)}")


def check_determinant() -> None:
    angles = [PI / 3, 5 * PI / 6, -5 * PI / 6, -PI / 3]
    radii = [mp.mpf("0.4"), mp.mpf("1.5"), mp.mpf("3.8")]
    max_err = mp.mpf(0)
    for ang in angles:
        for r in radii:
            z = r * mp.exp(I * ang)
            err = abs(det2(psi(z)) - 1)
            max_err = max(max_err, err)
            assert err < mp.mpf("1e-25"), f"Det failed at z={z}: {err}"
    print(f"[det]   max|det(Psi) - 1| = {mp.nstr(max_err, 4)}")


def normalized_M(z: mp.mpc, sec: int | None = None) -> mp.matrix:
    p = psi(z) if sec is None else psi_sector(sec, z)
    z_q = pow_principal(z, QUARTER)
    z_32 = pow_principal(z, THREE_HALVES)
    left = mp.matrix([[z_q, 0], [0, 1 / z_q]])
    right = diag_exp_sigma3(TWO_THIRDS * z_32)
    return N_AIRY_INV * left * p * right


def check_asymptotics() -> None:
    test_angles = [
        ("Om1", PI / 3, 1),
        ("Om2", 5 * PI / 6, 2),
        ("Om2_near_S3", PI - mp.mpf("1e-4"), 2),
        ("Om3_near_S3", -PI + mp.mpf("1e-4"), 3),
        ("Om3", -5 * PI / 6, 3),
        ("Om4", -PI / 3, 4),
    ]
    radii = [mp.mpf(20), mp.mpf(40), mp.mpf(80)]
    for label, ang, sec in test_angles:
        e0_list, e1_list, e2_list = [], [], []
        for r in radii:
            z = r * mp.exp(I * ang)
            M = normalized_M(z, sec)
            zm32 = pow_principal(z, -THREE_HALVES)
            zm3 = zm32 * zm32
            e0_list.append(mat_inf_norm(M - EYE2))
            e1_list.append(mat_inf_norm(M - (EYE2 + PSI1 * zm32)))
            e2_list.append(mat_inf_norm(M - (EYE2 + PSI1 * zm32 + PSI2 * zm3)))
        ratio0 = e0_list[1] / e0_list[2]
        ratio1 = e1_list[1] / e1_list[2]
        ratio2 = e2_list[1] / e2_list[2]
        print(
            f"[asym {label:11s}] e0(80)={mp.nstr(e0_list[2], 3)} (r40/80={mp.nstr(ratio0, 4)}~2.828), "
            f"e1(80)={mp.nstr(e1_list[2], 3)} (r40/80={mp.nstr(ratio1, 4)}~8.000), "
            f"e2(80)={mp.nstr(e2_list[2], 3)} (r40/80={mp.nstr(ratio2, 4)}~22.63)"
        )
        assert abs(ratio0 - mp.power(2, THREE_HALVES)) < mp.mpf("0.05")
        assert abs(ratio1 - 8) < mp.mpf("0.1")
        assert abs(ratio2 - mp.power(2, mp.mpf(9) / 2)) < mp.mpf("0.5")
        assert e1_list[2] * radii[2] ** 3 < mp.mpf("0.2")

    # Verify left-factored form in Remark 1.2.1(iv)
    z = mp.mpf(40) * mp.exp(I * PI / 3)
    z_q = pow_principal(z, QUARTER)
    z_mq = 1 / z_q
    zm32 = pow_principal(z, -THREE_HALVES)
    zm3 = zm32 * zm32
    left_num = mp.matrix([[z_mq, 0], [0, z_q]]) * N_AIRY * (EYE2 + PSI1 * zm32 + PSI2 * zm3) * N_AIRY_INV * mp.matrix([[z_q, 0], [0, z_mq]])
    left_exp = mp.matrix([
        [1 + mp.mpf(385) / 4608 * z ** (-3), 5 * I / 48 * z ** (-2)],
        [7 * I / 48 * z ** (-1), 1 - mp.mpf(455) / 4608 * z ** (-3)],
    ])
    err_lf = mat_inf_norm(left_num - left_exp)
    print(f"[left-factored] ||num - exp||_inf = {mp.nstr(err_lf, 4)}")
    assert err_lf < mp.mpf("1e-35")


def check_ode_and_schwarz() -> None:
    pts = [
        (1, mp.mpf("1.2") * mp.exp(I * PI / 3)),
        (2, mp.mpf("1.7") * mp.exp(I * 5 * PI / 6)),
        (3, mp.mpf("2.1") * mp.exp(-I * 5 * PI / 6)),
        (4, mp.mpf("0.9") * mp.exp(-I * PI / 3)),
    ]
    max_ode = mp.mpf(0)
    max_fd = mp.mpf(0)
    h = mp.mpf("1e-12")
    for sec, z in pts:
        A = mp.matrix([[0, I], [-I * z, 0]])
        assert A[0, 0] + A[1, 1] == 0
        max_ode = max(max_ode, mat_inf_norm(psi_sector_deriv(sec, z) - A * psi_sector(sec, z)))
        fd = (psi_sector(sec, z + h) - psi_sector(sec, z - h)) / (2 * h)
        max_fd = max(max_fd, mat_inf_norm(fd - A * psi_sector(sec, z)))

    max_schwarz = mp.mpf(0)
    for sec, z in pts:
        err = mat_inf_norm(psi(z) - SIGMA3 * mat_conj(psi(mp.conj(z))) * SIGMA3)
        max_schwarz = max(max_schwarz, err)

    print(f"[ode/schwarz] max_exact_ode={mp.nstr(max_ode, 4)}, max_fd_ode={mp.nstr(max_fd, 4)}, "
          f"max_schwarz={mp.nstr(max_schwarz, 4)}")
    assert max_ode < mp.mpf("1e-35")
    assert max_fd < mp.mpf("1e-15")
    assert max_schwarz < mp.mpf("1e-35")


def check_gluing() -> None:
    # Model single cut [a, b] = [-2, 0], edge b = 0, exact conformal map zeta(z) = z
    a = mp.mpf(-2)
    b = mp.mpf(0)

    def beta(z: mp.mpc) -> mp.mpc:
        return pow_principal((z - b) / (z - a), QUARTER)

    def p_inf(z: mp.mpc) -> mp.matrix:
        bz = beta(z)
        return N_AIRY_INV * mp.matrix([[1 / bz, 0], [0, bz]]) * N_AIRY

    def E_mat(z: mp.mpc, N: int) -> mp.matrix:
        s = pow_principal(mp.power(N, TWO_THIRDS) * z, QUARTER)
        return p_inf(z) * N_AIRY_INV * mp.matrix([[s, 0], [0, 1 / s]])

    # Jump cancellation of E(z) across (-1, 0) oriented outward (b -> -1)
    eps = mp.mpf("1e-14")
    r = mp.mpf("0.4")
    zp = r * mp.exp(I * (-PI + eps))
    zm = r * mp.exp(I * (PI - eps))
    e_jump = mat_inf_norm(E_mat(zp, 25) - E_mat(zm, 25))
    assert e_jump < mp.mpf("1e-11"), f"E jump failed: {e_jump}"

    # Verify single-cut explicit P^(inf) Psi_1 P^(inf)^-1 formula
    z_test = mp.exp(I * PI / 4)
    bz = beta(z_test)
    pred_mat = (mp.mpf(1) / 96) * mp.matrix([
        [7 * bz ** 2 - 5 / bz ** 2, I * (7 * bz ** 2 + 5 / bz ** 2)],
        [I * (7 * bz ** 2 + 5 / bz ** 2), -(7 * bz ** 2 - 5 / bz ** 2)],
    ])
    exact_mat = p_inf(z_test) * PSI1 * inv2(p_inf(z_test))
    err_pred_mat = mat_inf_norm(pred_mat - exact_mat)
    assert err_pred_mat < mp.mpf("1e-35")

    # Matching on |z| = 1
    errs = []
    for N in [10, 50, 200]:
        phi_z = TWO_THIRDS * pow_principal(z_test, THREE_HALVES)
        pb = E_mat(z_test, N) * psi(mp.power(N, TWO_THIRDS) * z_test) * diag_exp_sigma3(N * phi_z)
        match = pb * inv2(p_inf(z_test))
        err1 = mat_inf_norm(match - EYE2)
        err2 = mat_inf_norm(match - (EYE2 + exact_mat / (N * pow_principal(z_test, THREE_HALVES))))
        errs.append((N, err1, err2))
        assert err2 * (N ** 2) < mp.mpf("0.2")

    print(f"[gluing] e_jump(eps=1e-14)={mp.nstr(e_jump, 4)}, "
          f"pred_mat_err={mp.nstr(err_pred_mat, 4)}, "
          + ", ".join(f"N={N}: e1*N={mp.nstr(e1*N,4)}, e2*N^2={mp.nstr(e2*N**2,4)}" for N, e1, e2 in errs))


def main() -> None:
    check_connection_and_wronskian()
    check_cyclic_product()
    check_jumps()
    check_determinant()
    check_asymptotics()
    check_ode_and_schwarz()
    check_gluing()
    print("ALL CHECKS PASSED: Chapter 1 Airy Local Parametrix")


if __name__ == "__main__":
    main()
