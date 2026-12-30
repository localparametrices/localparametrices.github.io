"""Verification script for Chapter 3 (folder 19-birth-of-a-cut-hermite): Birth-of-a-Cut Hermite Local Parametrix.

Checks against the exact formulas in chapters/19-birth-of-a-cut-hermite/index.html:
1. Monic Hermite polynomials pi_n(z) = 2^{-n} H_n(z): orthogonality, L^2 norms
   h_n = sqrt(pi) * 2^{-n} * n!, three-term recurrence, and derivative identity.
2. Independent evaluation of the Cauchy transform C[pi_n e^{-s^2}](z) via:
   (a) exact closed form using erfc (Faddeeva function) and recurrence;
   (b) direct numerical quadrature along R (off-axis);
   (c) shifted-contour quadrature along R -/+ i*c right onto the real rays Sigma_1, Sigma_2.
3. Exact jump relations on both outward rays Sigma_1 = (0, +inf) and Sigma_2 = (-inf, 0)
   for Y_k(z) and normalized constant-jump Psi_k(z) = Y_k(z) exp(-z^2 sigma_3 / 2)
   for k = 0, 1, 2, 3 (both exact boundary values and eps = 1e-14 offsets), plus
   cyclic compatibility J_1(0) J_2(0) = I.
4. Unit determinant |det Y_k(z) - 1| < 1e-35 and |det Psi_k(z) - 1| < 1e-35 for k = 0, 1, 2, 3.
5. Exact large-z asymptotic expansion Y_k(z) z^{-k sigma_3} = I + Y_{k,1} z^{-1} + Y_{k,2} z^{-2} + O(z^{-3})
   for k = 0, 1, 2, 3 across sectors and near both rays Sigma_1, Sigma_2.
6. Exact first-order traceless matrix ODE Psi_k'(z) = A_k(z) Psi_k(z) with
   A_k(z) = -z sigma_3 + [sigma_3, Y_{k,1}] (both analytic derivative and central finite difference).
7. Schwarz reflection Y_k(z) = sigma_3 conj(Y_k(conj(z))) sigma_3 and parity
   Y_k(-z) = (-1)^k sigma_3 Y_k(z) sigma_3 for k = 0, 1, 2, 3.
8. Local gluing recipe: exact jumps and O(N^{-1/2}) / O(N^{-1}) matching on |z| = 1
   under zeta = N^{1/2} f(z) with c_N = lambda N^k for k = 0, 1, 2, 3.
9. Companion remark: Laguerre hard-edge outpost model RHP Y_k^{(alpha)}(z) (Bertola-Lee 2010)
   for alpha = 1/2 and k = 0, 1, 2 (norms, jump on Sigma_1, unit determinant, Y_{k,1}^{(alpha)}).
"""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 45

I = mp.j
PI = mp.pi
TWO_PI = 2 * PI
SQRT_PI = mp.sqrt(PI)
HALF = mp.mpf(1) / 2

SIGMA1 = mp.matrix([[0, 1], [1, 0]])
SIGMA3 = mp.matrix([[1, 0], [0, -1]])
EYE2 = mp.eye(2)

J_PSI_1 = mp.matrix([[1, 1], [0, 1]])
J_PSI_2 = mp.matrix([[1, -1], [0, 1]])


def mat_inf_norm(M: mp.matrix) -> mp.mpf:
    return max(abs(M[r, c]) for r in range(M.rows) for c in range(M.cols))


def det2(M: mp.matrix) -> mp.mpc:
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]


def inv2(M: mp.matrix) -> mp.matrix:
    d = det2(M)
    return mp.matrix([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]]) / d


def mat_conj(M: mp.matrix) -> mp.matrix:
    return mp.matrix([[mp.conj(M[r, c]) for c in range(M.cols)] for r in range(M.rows)])


def diag_exp_sigma3(w: mp.mpc) -> mp.matrix:
    return mp.matrix([[mp.exp(w), 0], [0, mp.exp(-w)]])


def diag_pow_sigma3(z: mp.mpc, k: int) -> mp.matrix:
    if k == 0:
        return EYE2
    zk = z ** k
    return mp.matrix([[zk, 0], [0, 1 / zk]])


# ---------------------------------------------------------------------------
# Monic Hermite polynomials pi_n(z) = 2^{-n} H_n(z) and Cauchy transforms
# ---------------------------------------------------------------------------

def h_norm(n: int) -> mp.mpf:
    """Squared L^2(R, e^{-s^2} ds) norm of monic Hermite polynomial pi_n."""
    return SQRT_PI * mp.factorial(n) / (mp.mpf(2) ** n)


def pi_hermite(n: int, z: mp.mpc) -> mp.mpc:
    """Monic Hermite polynomial pi_n(z) = 2^{-n} H_n(z)."""
    return mp.hermite(n, z) / (mp.mpf(2) ** n)


def pi_hermite_deriv(n: int, z: mp.mpc) -> mp.mpc:
    """Derivative pi_n'(z) = n * pi_{n-1}(z)."""
    if n == 0:
        return mp.mpc(0)
    return n * pi_hermite(n - 1, z)


def cauchy_w_exact(z: mp.mpc, side: int) -> mp.mpc:
    """Exact Cauchy transform C[e^{-s^2}](z) analytically continued from C_+ (side=+1) or C_- (side=-1)."""
    if side == +1:
        return HALF * mp.exp(-z * z) * mp.erfc(-I * z)
    if side == -1:
        return -HALF * mp.exp(-z * z) * mp.erfc(I * z)
    raise ValueError(f"side must be +1 or -1, got {side}")


def cauchy_pi_exact(n: int, z: mp.mpc, side: int) -> mp.mpc:
    """Exact Cauchy transform C[pi_n e^{-s^2}](z) from C_+ (side=+1) or C_- (side=-1)."""
    c0 = cauchy_w_exact(z, side)
    if n == 0:
        return c0
    c1 = z * c0 - I / (2 * SQRT_PI)
    if n == 1:
        return c1
    c_prev, c_curr = c0, c1
    for m in range(1, n):
        c_next = z * c_curr - (mp.mpf(m) / 2) * c_prev
        c_prev, c_curr = c_curr, c_next
    return c_curr


def cauchy_pi_deriv_exact(n: int, z: mp.mpc, side: int) -> mp.mpc:
    """Exact analytic derivative d/dz C[pi_n e^{-s^2}](z) via integration by parts.

    Using (pi_n(s) e^{-s^2})' = (n pi_{n-1}(s) - 2 s pi_n(s)) e^{-s^2} and
    s/(s - z) = 1 + z/(s - z):
      d/dz C[pi_n w](z) = n C[pi_{n-1} w](z) - 2 z C[pi_n w](z) + (i / sqrt(pi)) delta_{n, 0}.
    """
    cn = cauchy_pi_exact(n, z, side)
    if n == 0:
        return -2 * z * cn + I / SQRT_PI
    return n * cauchy_pi_exact(n - 1, z, side) - 2 * z * cn


def cauchy_pi_quad(n: int, z: mp.mpc, shift: mp.mpf = mp.mpf(0)) -> mp.mpc:
    """Direct numerical quadrature of C[pi_n e^{-s^2}](z) along s = t + i*shift, t in [-12, 12].

    Note e^{-144} < 3e-63, so truncation at |t| = 12 is exact to > 60 digits.
    """
    L = mp.mpf(12)
    def integrand(t: mp.mpf) -> mp.mpc:
        s = t + I * shift
        return pi_hermite(n, s) * mp.exp(-s * s) / (s - z)
    val = mp.quad(integrand, [-L, -3, 0, 3, L])
    return val / (TWO_PI * I)


# ---------------------------------------------------------------------------
# Model RHP solutions Y_k(z), Psi_k(z), asymptotic matrices, and ODE matrix
# ---------------------------------------------------------------------------

def J_Y(ray: int, z: mp.mpc) -> mp.matrix:
    """Outward-ray jump matrix for Y_k(z) on Sigma_1 (ray=1) or Sigma_2 (ray=2)."""
    w = mp.exp(-z * z)
    if ray == 1:
        return mp.matrix([[1, w], [0, 1]])
    if ray == 2:
        return mp.matrix([[1, -w], [0, 1]])
    raise ValueError(f"ray must be 1 or 2, got {ray}")


def Y_k_side(k: int, z: mp.mpc, side: int, use_quad: bool = False, shift: mp.mpf = mp.mpf(0)) -> mp.matrix:
    """Evaluate Y_k(z) on C_+ (side=+1) or C_- (side=-1), including boundary limits on R."""
    def C_eval(n: int) -> mp.mpc:
        if use_quad:
            return cauchy_pi_quad(n, z, shift=shift)
        return cauchy_pi_exact(n, z, side)

    if k == 0:
        return mp.matrix([[1, C_eval(0)], [0, 1]])
    ck = -TWO_PI * I / h_norm(k - 1)
    return mp.matrix([
        [pi_hermite(k, z), C_eval(k)],
        [ck * pi_hermite(k - 1, z), ck * C_eval(k - 1)],
    ])


def Y_k(k: int, z: mp.mpc) -> mp.matrix:
    im_z = mp.im(z)
    if im_z > 0:
        return Y_k_side(k, z, +1)
    if im_z < 0:
        return Y_k_side(k, z, -1)
    raise ValueError(f"Point lies on the jump contour R: z={z}")


def Psi_k_side(k: int, z: mp.mpc, side: int) -> mp.matrix:
    return Y_k_side(k, z, side) * diag_exp_sigma3(-HALF * z * z)


def Psi_k(k: int, z: mp.mpc) -> mp.matrix:
    return Y_k(k, z) * diag_exp_sigma3(-HALF * z * z)


def Psi_k_deriv(k: int, z: mp.mpc) -> mp.matrix:
    """Exact analytic derivative d/dz Psi_k(z) using exact derivative of pi_n and C[pi_n w]."""
    side = +1 if mp.im(z) > 0 else -1
    if k == 0:
        dY = mp.matrix([[0, cauchy_pi_deriv_exact(0, z, side)], [0, 0]])
    else:
        ck = -TWO_PI * I / h_norm(k - 1)
        dY = mp.matrix([
            [pi_hermite_deriv(k, z), cauchy_pi_deriv_exact(k, z, side)],
            [ck * pi_hermite_deriv(k - 1, z), ck * cauchy_pi_deriv_exact(k - 1, z, side)],
        ])
    Y = Y_k_side(k, z, side)
    E = diag_exp_sigma3(-HALF * z * z)
    return (dY - z * Y * SIGMA3) * E


def Y_k1(k: int) -> mp.matrix:
    b_k = I * h_norm(k) / TWO_PI
    if k == 0:
        return mp.matrix([[0, b_k], [0, 0]])
    c_k = -TWO_PI * I / h_norm(k - 1)
    return mp.matrix([[0, b_k], [c_k, 0]])


def Y_k2(k: int) -> mp.matrix:
    return mp.matrix([
        [-mp.mpf(k * (k - 1)) / 4, 0],
        [0, mp.mpf(k * (k + 1)) / 4],
    ])


def A_k_ode(k: int, z: mp.mpc) -> mp.matrix:
    """ODE coefficient matrix A_k(z) = -z sigma_3 + [sigma_3, Y_{k,1}]."""
    y1 = Y_k1(k)
    return -z * SIGMA3 + (SIGMA3 * y1 - y1 * SIGMA3)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_hermite_orthogonality() -> None:
    max_orth = mp.mpf(0)
    L = mp.mpf(12)
    for m in range(4):
        for n in range(4):
            val = mp.quad(lambda s: pi_hermite(m, s) * pi_hermite(n, s) * mp.exp(-s * s), [-L, 0, L])
            target = h_norm(n) if m == n else mp.mpf(0)
            max_orth = max(max_orth, abs(val - target))
    # Recurrence and derivative checks
    z_pts = [mp.mpc("0.4", "0.7"), mp.mpc("-1.3", "0.5"), mp.mpc("2.1", "-0.9")]
    max_rec = mp.mpf(0)
    max_der = mp.mpf(0)
    for z in z_pts:
        for n in range(1, 4):
            lhs = pi_hermite(n + 1, z)
            rhs = z * pi_hermite(n, z) - (mp.mpf(n) / 2) * pi_hermite(n - 1, z)
            max_rec = max(max_rec, abs(lhs - rhs))
            # Check derivative via mp.diff
            d_num = mp.diff(lambda w: pi_hermite(n, w), z)
            max_der = max(max_der, abs(d_num - pi_hermite_deriv(n, z)))
    print(f"[orth/rec] max_orth={mp.nstr(max_orth, 4)}, max_rec={mp.nstr(max_rec, 4)}, max_der={mp.nstr(max_der, 4)}")
    assert max_orth < mp.mpf("1e-38")
    assert max_rec < mp.mpf("1e-40")
    assert max_der < mp.mpf("1e-35")


def check_cauchy_quadrature_agreement() -> None:
    """Cross-check exact erfc+recurrence Cauchy transform against direct quadrature."""
    # Off-axis points
    pts = [mp.mpc("0.8", "0.9"), mp.mpc("-1.4", "0.7"), mp.mpc("1.2", "-0.6"), mp.mpc("-0.5", "-1.1")]
    max_off = mp.mpf(0)
    for n in range(4):
        for z in pts:
            side = +1 if mp.im(z) > 0 else -1
            c_exact = cauchy_pi_exact(n, z, side)
            c_quad = cauchy_pi_quad(n, z, shift=mp.mpf(0))
            max_off = max(max_off, abs(c_exact - c_quad))

    # Boundary values right ON Sigma_1 and Sigma_2 via shifted-contour quadrature (shift = -/+ 1)
    xs = [mp.mpf("0.4"), mp.mpf("1.5"), mp.mpf("-0.4"), mp.mpf("-1.5")]
    max_bnd = mp.mpf(0)
    for n in range(4):
        for x in xs:
            # C_+ limit: deform contour into lower half-plane (shift = -1)
            c_plus_exact = cauchy_pi_exact(n, mp.mpc(x), +1)
            c_plus_quad = cauchy_pi_quad(n, mp.mpc(x), shift=mp.mpf(-1))
            # C_- limit: deform contour into upper half-plane (shift = +1)
            c_minus_exact = cauchy_pi_exact(n, mp.mpc(x), -1)
            c_minus_quad = cauchy_pi_quad(n, mp.mpc(x), shift=mp.mpf(+1))
            max_bnd = max(max_bnd, abs(c_plus_exact - c_plus_quad), abs(c_minus_exact - c_minus_quad))

    print(f"[cauchy]   max_off_axis={mp.nstr(max_off, 4)}, max_on_ray_shifted_quad={mp.nstr(max_bnd, 4)}")
    assert max_off < mp.mpf("1e-38")
    assert max_bnd < mp.mpf("1e-38")


def check_jumps_and_cyclic() -> None:
    # Cyclic compatibility at 0
    cyc_Y = mat_inf_norm(J_Y(1, mp.mpc(0)) * J_Y(2, mp.mpc(0)) - EYE2)
    cyc_Psi = mat_inf_norm(J_PSI_1 * J_PSI_2 - EYE2)
    assert cyc_Y < mp.mpf("1e-40")
    assert cyc_Psi < mp.mpf("1e-40")

    radii = [mp.mpf("0.3"), mp.mpf("1.1"), mp.mpf("2.4")]
    eps = mp.mpf("1e-14")
    max_exact_Y = mp.mpf(0)
    max_quad_Y = mp.mpf(0)
    max_exact_Psi = mp.mpf(0)
    max_off_Y = mp.mpf(0)
    max_off_Psi = mp.mpf(0)

    for k in range(4):
        for r in radii:
            # Ray Sigma_1 = (0, +inf), outward 0 -> +inf: + bank is C_+ (side=+1), - bank is C_- (side=-1)
            z1 = mp.mpc(r)
            Yp = Y_k_side(k, z1, +1)
            Ym = Y_k_side(k, z1, -1)
            max_exact_Y = max(max_exact_Y, mat_inf_norm(Yp - Ym * J_Y(1, z1)))

            # Direct shifted-contour quadrature check on Sigma_1
            Yp_q = Y_k_side(k, z1, +1, use_quad=True, shift=mp.mpf(-1))
            Ym_q = Y_k_side(k, z1, -1, use_quad=True, shift=mp.mpf(+1))
            max_quad_Y = max(max_quad_Y, mat_inf_norm(Yp_q - Ym_q * J_Y(1, z1)))

            Psip = Psi_k_side(k, z1, +1)
            Psim = Psi_k_side(k, z1, -1)
            max_exact_Psi = max(max_exact_Psi, mat_inf_norm(Psip - Psim * J_PSI_1))

            # Finite offset across Sigma_1
            max_off_Y = max(max_off_Y, mat_inf_norm(Y_k(k, z1 + I * eps) - Y_k(k, z1 - I * eps) * J_Y(1, z1)))
            max_off_Psi = max(max_off_Psi, mat_inf_norm(Psi_k(k, z1 + I * eps) - Psi_k(k, z1 - I * eps) * J_PSI_1))

            # Ray Sigma_2 = (-inf, 0), outward 0 -> -inf (REVERSED!): + bank is C_- (side=-1), - bank is C_+ (side=+1)
            z2 = mp.mpc(-r)
            Yp2 = Y_k_side(k, z2, -1)
            Ym2 = Y_k_side(k, z2, +1)
            max_exact_Y = max(max_exact_Y, mat_inf_norm(Yp2 - Ym2 * J_Y(2, z2)))

            # Direct shifted-contour quadrature check on Sigma_2
            Yp2_q = Y_k_side(k, z2, -1, use_quad=True, shift=mp.mpf(+1))
            Ym2_q = Y_k_side(k, z2, +1, use_quad=True, shift=mp.mpf(-1))
            max_quad_Y = max(max_quad_Y, mat_inf_norm(Yp2_q - Ym2_q * J_Y(2, z2)))

            Psip2 = Psi_k_side(k, z2, -1)
            Psim2 = Psi_k_side(k, z2, +1)
            max_exact_Psi = max(max_exact_Psi, mat_inf_norm(Psip2 - Psim2 * J_PSI_2))

            # Finite offset across Sigma_2 (+ bank is lower half-plane, - bank is upper half-plane)
            max_off_Y = max(max_off_Y, mat_inf_norm(Y_k(k, z2 - I * eps) - Y_k(k, z2 + I * eps) * J_Y(2, z2)))
            max_off_Psi = max(max_off_Psi, mat_inf_norm(Psi_k(k, z2 - I * eps) - Psi_k(k, z2 + I * eps) * J_PSI_2))

    print(
        f"[jumps]    cyc_Y={mp.nstr(cyc_Y, 3)}, max_exact_Y={mp.nstr(max_exact_Y, 4)}, "
        f"max_quad_Y={mp.nstr(max_quad_Y, 4)}, max_exact_Psi={mp.nstr(max_exact_Psi, 4)}, "
        f"max_off_Y={mp.nstr(max_off_Y, 4)}, max_off_Psi={mp.nstr(max_off_Psi, 4)}"
    )
    assert max_exact_Y < mp.mpf("1e-38")
    assert max_quad_Y < mp.mpf("1e-37")
    assert max_exact_Psi < mp.mpf("1e-37")
    assert max_off_Y < mp.mpf("1e-11")
    assert max_off_Psi < mp.mpf("1e-10")


def check_determinant() -> None:
    pts = [
        mp.mpc("0.5", "0.8"),
        mp.mpc("-1.2", "0.6"),
        mp.mpc("-0.7", "-1.3"),
        mp.mpc("2.1", "-0.4"),
        mp.mpc("0.0", "1.7"),
        mp.mpc("0.0", "-0.3"),
    ]
    max_Y = mp.mpf(0)
    max_Psi = mp.mpf(0)
    for k in range(4):
        for z in pts:
            max_Y = max(max_Y, abs(det2(Y_k(k, z)) - 1))
            max_Psi = max(max_Psi, abs(det2(Psi_k(k, z)) - 1))
        # Also on the rays from both banks
        for x in [mp.mpf("0.7"), mp.mpf("-0.7"), mp.mpf("0.0")]:
            for side in (+1, -1):
                max_Y = max(max_Y, abs(det2(Y_k_side(k, mp.mpc(x), side)) - 1))
                max_Psi = max(max_Psi, abs(det2(Psi_k_side(k, mp.mpc(x), side)) - 1))
    print(f"[det]      max|det(Y_k)-1|={mp.nstr(max_Y, 4)}, max|det(Psi_k)-1|={mp.nstr(max_Psi, 4)}")
    assert max_Y < mp.mpf("1e-38")
    assert max_Psi < mp.mpf("1e-37")


def check_asymptotics() -> None:
    angles = [
        ("Om1", PI / 6),
        ("Om1_near_S1", mp.mpf("1e-3")),
        ("Om1_near_S2", PI - mp.mpf("1e-3")),
        ("Om2_near_S2", -PI + mp.mpf("1e-3")),
        ("Om2", -5 * PI / 6),
        ("Om2_near_S1", -mp.mpf("1e-3")),
    ]
    radii = [mp.mpf(30), mp.mpf(60), mp.mpf(120)]
    for k in range(4):
        y1 = Y_k1(k)
        y2 = Y_k2(k)
        # Verify determinant identity at O(z^{-1}) and O(z^{-2})
        tr1 = y1[0, 0] + y1[1, 1]
        tr2_det1 = (y2[0, 0] + y2[1, 1]) + det2(y1)
        assert abs(tr1) < mp.mpf("1e-40")
        assert abs(tr2_det1) < mp.mpf("1e-40")

        worst_r0_dev = mp.mpf(0)
        worst_r1_dev = mp.mpf(0)
        worst_r2_dev = mp.mpf(0)
        worst_e1_r2 = mp.mpf(0)
        for _label, ang in angles:
            e0s, e1s, e2s = [], [], []
            for r in radii:
                z = r * mp.exp(I * ang)
                M = Y_k(k, z) * diag_pow_sigma3(z, -k)
                e0s.append(mat_inf_norm(M - EYE2))
                e1s.append(mat_inf_norm(M - (EYE2 + y1 / z)))
                e2s.append(mat_inf_norm(M - (EYE2 + y1 / z + y2 / (z * z))))
            r0 = e0s[1] / e0s[2]  # expect 2^1 = 2
            r1 = e1s[1] / e1s[2]  # expect 2^2 = 4 (or 2^3 = 8 for k = 0 since Y_{0,2} = 0)
            r2 = e2s[1] / e2s[2]  # expect 2^3 = 8
            exp_r1 = mp.mpf(8) if k == 0 else mp.mpf(4)
            worst_r0_dev = max(worst_r0_dev, abs(r0 - 2))
            worst_r1_dev = max(worst_r1_dev, abs(r1 - exp_r1))
            worst_r2_dev = max(worst_r2_dev, abs(r2 - 8))
            worst_e1_r2 = max(worst_e1_r2, e1s[2] * (radii[2] ** 2))
        print(
            f"[asym k={k}] max|r0-2|={mp.nstr(worst_r0_dev, 3)}, "
            f"max|r1-{'8' if k==0 else '4'}|={mp.nstr(worst_r1_dev, 3)}, "
            f"max|r2-8|={mp.nstr(worst_r2_dev, 3)}, e1(120)*120^2={mp.nstr(worst_e1_r2, 4)}"
        )
        assert worst_r0_dev < mp.mpf("0.01")
        assert worst_r1_dev < mp.mpf("0.05")
        assert worst_r2_dev < mp.mpf("0.05")


def check_ode_and_symmetries() -> None:
    pts = [
        mp.mpc("0.7", "0.9"),
        mp.mpc("-1.3", "0.8"),
        mp.mpc("-0.9", "-1.1"),
        mp.mpc("1.6", "-0.6"),
    ]
    h = mp.mpf("1e-12")
    max_ode_exact = mp.mpf(0)
    max_ode_fd = mp.mpf(0)
    max_det_A = mp.mpf(0)
    max_schwarz = mp.mpf(0)
    max_parity = mp.mpf(0)

    for k in range(4):
        for z in pts:
            A = A_k_ode(k, z)
            assert abs(A[0, 0] + A[1, 1]) < mp.mpf("1e-40")
            max_det_A = max(max_det_A, abs(det2(A) - (-z * z + 2 * k)))

            P = Psi_k(k, z)
            dP_exact = Psi_k_deriv(k, z)
            max_ode_exact = max(max_ode_exact, mat_inf_norm(dP_exact - A * P))

            dP_fd = (Psi_k(k, z + h) - Psi_k(k, z - h)) / (2 * h)
            max_ode_fd = max(max_ode_fd, mat_inf_norm(dP_fd - A * P))

            # Schwarz reflection: Y_k(z) = sigma_3 conj(Y_k(conj(z))) sigma_3
            Y = Y_k(k, z)
            max_schwarz = max(max_schwarz, mat_inf_norm(Y - SIGMA3 * mat_conj(Y_k(k, mp.conj(z))) * SIGMA3))
            max_schwarz = max(max_schwarz, mat_inf_norm(P - SIGMA3 * mat_conj(Psi_k(k, mp.conj(z))) * SIGMA3))

            # Parity: Y_k(-z) = (-1)^k sigma_3 Y_k(z) sigma_3
            sgn = -1 if (k % 2 == 1) else 1
            max_parity = max(max_parity, mat_inf_norm(Y_k(k, -z) - sgn * SIGMA3 * Y * SIGMA3))
            max_parity = max(max_parity, mat_inf_norm(Psi_k(k, -z) - sgn * SIGMA3 * P * SIGMA3))

    print(
        f"[ode/sym]  max_exact_ode={mp.nstr(max_ode_exact, 4)}, max_fd_ode={mp.nstr(max_ode_fd, 4)}, "
        f"max|detA-(-z^2+2k)|={mp.nstr(max_det_A, 3)}, max_schwarz={mp.nstr(max_schwarz, 4)}, "
        f"max_parity={mp.nstr(max_parity, 4)}"
    )
    assert max_ode_exact < mp.mpf("1e-37")
    assert max_ode_fd < mp.mpf("1e-14")
    assert max_det_A < mp.mpf("1e-38")
    assert max_schwarz < mp.mpf("1e-38")
    assert max_parity < mp.mpf("1e-38")


def check_gluing() -> None:
    """Verify exact local gluing and O(N^{-1/2}) matching for k = 0, 1, 2, 3."""
    lam = mp.mpf("1.7")
    z_test = mp.exp(I * PI / 4)  # on |z| = 1

    def E_hat(z: mp.mpc) -> mp.matrix:
        # Holomorphic unimodular factor exp((z/4) sigma_1)
        c = mp.cosh(z / 4)
        s = mp.sinh(z / 4)
        return mp.matrix([[c, s], [s, c]])

    for k in range(4):
        # Jump check on Sigma_1 and Sigma_2 at N = 50
        N0 = mp.mpf(50)
        cN0 = lam * (N0 ** k)
        for ray, x in [(1, mp.mpf("0.4")), (2, mp.mpf("-0.4"))]:
            z = mp.mpc(x)
            zeta = mp.sqrt(N0) * z
            E_k = E_hat(z) * diag_exp_sigma3(HALF * mp.log(lam))
            # + and - banks under outward orientation
            s_plus, s_minus = (+1, -1) if ray == 1 else (-1, +1)
            Pp = E_k * Y_k_side(k, zeta, s_plus) * diag_exp_sigma3(-HALF * mp.log(cN0))
            Pm = E_k * Y_k_side(k, zeta, s_minus) * diag_exp_sigma3(-HALF * mp.log(cN0))
            sgn = +1 if ray == 1 else -1
            J_target = mp.matrix([[1, sgn * cN0 * mp.exp(-N0 * z * z)], [0, 1]])
            err_j = mat_inf_norm(Pp - Pm * J_target)
            assert err_j < mp.mpf("1e-35"), f"Gluing jump failed for k={k}, ray={ray}: {err_j}"

        # Matching check on |z| = 1 as N = 100, 400, 1600 (sqrt(N) = 10, 20, 40)
        eh = E_hat(z_test)
        eh_inv = inv2(eh)
        P_inf_k = eh * diag_pow_sigma3(z_test, k)
        P_inf_k_inv = inv2(P_inf_k)
        lead_coeff = eh * diag_exp_sigma3(HALF * mp.log(lam)) * Y_k1(k) * diag_exp_sigma3(-HALF * mp.log(lam)) * eh_inv / z_test

        e1s, e2s = [], []
        Ns = [mp.mpf(100), mp.mpf(400), mp.mpf(1600)]
        for N in Ns:
            cN = lam * (N ** k)
            zeta = mp.sqrt(N) * z_test
            E_k = eh * diag_exp_sigma3(HALF * mp.log(lam))
            P_loc = E_k * Y_k(k, zeta) * diag_exp_sigma3(-HALF * mp.log(cN))
            ratio = P_loc * P_inf_k_inv
            e1s.append(mat_inf_norm(ratio - EYE2))
            e2s.append(mat_inf_norm(ratio - (EYE2 + lead_coeff / mp.sqrt(N))))

        r_e1 = e1s[1] / e1s[2]  # expect 2 (N^{-1/2})
        r_e2 = e2s[1] / e2s[2]  # expect 4 (N^{-1}), or 8 (N^{-3/2}) for k = 0 since Y_{0,2} = 0
        exp_r_e2 = mp.mpf(8) if k == 0 else mp.mpf(4)
        print(
            f"[gluing k={k}] e1(1600)*40={mp.nstr(e1s[2]*40, 4)} (r={mp.nstr(r_e1, 4)}~2), "
            f"e2(1600)*1600={mp.nstr(e2s[2]*1600, 4)} (r={mp.nstr(r_e2, 4)}~{int(exp_r_e2)})"
        )
        assert abs(r_e1 - 2) < mp.mpf("0.05")
        assert abs(r_e2 - exp_r_e2) < mp.mpf("0.15")


def check_laguerre_companion() -> None:
    """Verify Laguerre hard-edge outpost companion remark (Bertola-Lee 2010) for alpha = 1/2, k = 0, 1, 2."""
    alpha = HALF

    def pi_lag(n: int, z: mp.mpc) -> mp.mpc:
        # Exact monic generalized Laguerre polynomial: sum_{l=0}^n (-1)^{n-l} C(n,l) Gamma(n+a+1)/Gamma(l+a+1) z^l
        total = mp.mpc(0)
        for ell in range(n + 1):
            term = ((-1) ** (n - ell)) * mp.binomial(n, ell) * (mp.gamma(n + alpha + 1) / mp.gamma(ell + alpha + 1)) * (z ** ell)
            total += term
        return total

    # Cross-check pi_lag against mp.laguerre at a non-root point
    for n in range(3):
        z_chk = mp.mpf("2.3")
        assert abs(pi_lag(n, z_chk) - ((-1) ** n) * mp.factorial(n) * mp.laguerre(n, alpha, z_chk)) < mp.mpf("1e-40")

    def h_lag(n: int) -> mp.mpf:
        return mp.factorial(n) * mp.gamma(n + alpha + 1)

    def cauchy_lag(n: int, z: mp.mpc) -> mp.mpc:
        # Direct quadrature on (0, inf) with substitution s = u^2 so s^{1/2} ds = 2 u^2 du (smooth at u=0!)
        def integrand(u: mp.mpf) -> mp.mpc:
            s = u * u
            return pi_lag(n, s) * (u ** 2) * mp.exp(-s) * 2 / (s - z)
        return mp.quad(integrand, [0, 1, 3, 6, 12]) / (TWO_PI * I)

    # 1. Orthogonality norms
    max_orth = mp.mpf(0)
    for m in range(3):
        for n in range(3):
            val = mp.quad(lambda u: pi_lag(m, u * u) * pi_lag(n, u * u) * (u ** 2) * mp.exp(-u * u) * 2, [0, 1, 3, 6, 12])
            target = h_lag(n) if m == n else mp.mpf(0)
            max_orth = max(max_orth, abs(val - target))

    # 2. Determinant, jump (via offset across Sigma_1), and Y_{k,1}^{(alpha)}
    def Y_lag(k: int, z: mp.mpc) -> mp.matrix:
        if k == 0:
            return mp.matrix([[1, cauchy_lag(0, z)], [0, 1]])
        ck = -TWO_PI * I / h_lag(k - 1)
        return mp.matrix([
            [pi_lag(k, z), cauchy_lag(k, z)],
            [ck * pi_lag(k - 1, z), ck * cauchy_lag(k - 1, z)],
        ])

    def Y_lag_1(k: int) -> mp.matrix:
        b = I * h_lag(k) / TWO_PI
        if k == 0:
            return mp.matrix([[0, b], [0, 0]])
        c = -TWO_PI * I / h_lag(k - 1)
        d = mp.mpf(k) * (k + alpha)
        return mp.matrix([[-d, b], [c, d]])

    max_det = mp.mpf(0)
    max_jump = mp.mpf(0)
    max_asym_err = mp.mpf(0)
    z_det = mp.mpc("-1.2", "0.9")
    x0 = mp.mpf("1.5")
    eps = mp.mpf("1e-8")

    for k in range(3):
        max_det = max(max_det, abs(det2(Y_lag(k, z_det)) - 1))
        # Jump across Sigma_1 = (0, inf) via small offset +i*eps vs -i*eps
        # Wait: evaluate directly with deformed ray e^{-/+ i*pi/6} R_+ for exact boundary values!
        def cauchy_lag_ray(n: int, x: mp.mpf, side: int) -> mp.mpc:
            theta = -PI / 6 if side == +1 else +PI / 6
            ep = mp.exp(I * theta)
            # s = ep * u^2, ds = 2 ep u du, s^{1/2} = exp(i*theta/2) u
            ep_half = mp.exp(I * theta / 2)
            def integrand(u: mp.mpf) -> mp.mpc:
                s = ep * u * u
                return pi_lag(n, s) * ep_half * (u ** 2) * mp.exp(-s) * (2 * ep) / (s - x)
            return mp.quad(integrand, [0, 1, 3, 6, 12]) / (TWO_PI * I)

        def Y_lag_bnd(k_: int, x: mp.mpf, side: int) -> mp.matrix:
            if k_ == 0:
                return mp.matrix([[1, cauchy_lag_ray(0, x, side)], [0, 1]])
            ck = -TWO_PI * I / h_lag(k_ - 1)
            return mp.matrix([
                [pi_lag(k_, x), cauchy_lag_ray(k_, x, side)],
                [ck * pi_lag(k_ - 1, x), ck * cauchy_lag_ray(k_ - 1, x, side)],
            ])

        J_lag = mp.matrix([[1, (x0 ** alpha) * mp.exp(-x0)], [0, 1]])
        max_jump = max(max_jump, mat_inf_norm(Y_lag_bnd(k, x0, +1) - Y_lag_bnd(k, x0, -1) * J_lag))

        # Large-z check on negative real axis z = -R
        y1_exact = Y_lag_1(k)
        R = mp.mpf(200)
        z_big = mp.mpc(-R, 0)
        M = Y_lag(k, z_big) * diag_pow_sigma3(z_big, -k)
        err2 = mat_inf_norm(M - (EYE2 + y1_exact / z_big)) * (R ** 2)
        max_asym_err = max(max_asym_err, err2)

    print(
        f"[laguerre] max_orth={mp.nstr(max_orth, 4)}, max_det={mp.nstr(max_det, 4)}, "
        f"max_jump={mp.nstr(max_jump, 4)}, max(e2*200^2)={mp.nstr(max_asym_err, 4)}"
    )
    assert max_orth < mp.mpf("1e-38")
    assert max_det < mp.mpf("1e-36")
    assert max_jump < mp.mpf("1e-36")
    assert max_asym_err < mp.mpf("30")


def main() -> None:
    check_hermite_orthogonality()
    check_cauchy_quadrature_agreement()
    check_jumps_and_cyclic()
    check_determinant()
    check_asymptotics()
    check_ode_and_symmetries()
    check_gluing()
    check_laguerre_companion()
    print("ALL CHECKS PASSED: Chapter 3 (19-birth-of-a-cut-hermite) Birth-of-a-Cut Hermite Local Parametrix")


if __name__ == "__main__":
    main()
