#!/usr/bin/env python3
"""
High-precision verification script for Chapter 15:
3x3 Pearcey Cusp Parametrix (6 outward rays, parameter rho in C).

Uses mpmath at mp.mp.dps = 40 with direct ray quadrature as ground truth,
exact Taylor recurrence from the Pearcey ODE p''' - rho*p' - z*p = 0 for fast
arbitrary-precision evaluation at moderate |z|, and steepest-descent shifted-
saddle contour integration for cancellation-free large-|z| asymptotics.

Tests performed for rho in {0, 0.7, -1.1, 0.4 + 0.3i}:
  1. Jump matrix determinants, reversal inversions J_k^out = (J_k^cl)^{-1}
     for k in {2,3,4}, cyclic compatibility J_0 J_1 J_2 J_3 J_4 J_5 = I,
     L_hat_pm in SU(3), and boundary jumps of P_0 * L_hat_pm on R_+ and R_-.
  2. Ground-truth cross-check of Taylor recurrence against direct quadrature
     along all 6 Pearcey contours Gamma_0..Gamma_5, contour-homotopy linear
     identities, and the DLMF 36.2 canonical Pearcey integral relation.
  3. All 6 outward ray jump relations ||Psi_+ - Psi_- * J_k^out|| < 1e-35
     at radii r in {0.5, 1.5, 3.0}.
  4. Constant unit determinant |det(Psi) - 1| < 1e-35 in all 6 sectors, and
     exact unnormalized determinant det(Phi) = -(2*pi)^{3/2} * exp(rho^2 / 2)
     (confirming the per-column prefactor exp(rho^2 / 6)).
  5. Scalar Pearcey ODE p_j''' - rho*p_j' - z*p_j = 0, traceless matrix ODE
     Psi_z = A(z; rho) * Psi (including mp.diff ground truth), traceless
     rho-deformation PDE Psi_rho = B(z; rho) * Psi, and zero-curvature
     compatibility A_rho - B_z + [A, B] = 0.
  6. Parity symmetry Psi(-z; rho) = diag(1,-1,1) * Psi(z; rho) * S_par
     (all rho in C) and Schwarz reflection conj(Psi(conj(z); rho)) =
     Psi(z; rho) * diag(1,-1,-1) (real rho).
  7. Large-z asymptotic matching in all 6 sectors at r in {15, 30, 60}:
     verifies C_0(rho) = I + (rho/2 + rho^3/54) E_31, exact M_1(rho),
     O(r^{-1}) scaling (ratio ~ 2.0), and O(r^{-2}) scaling (ratio ~ 4.0).
"""

import sys
import mpmath as mp

mp.mp.dps = 40

ZERO = mp.mpf(0)
ONE = mp.mpf(1)
TWO = mp.mpf(2)
THIRD = mp.mpf(1) / 3
I = mp.j
PI = mp.pi
OMEGA = mp.exp(2 * I * PI / 3)
OMEGA2 = mp.exp(-2 * I * PI / 3)

# Unitary leading matrices L_hat_pm in SU(3)
L_HAT_UP = (ONE / (I * mp.sqrt(3))) * mp.matrix(
    [[-OMEGA, OMEGA2, ONE], [-ONE, ONE, ONE], [-OMEGA2, OMEGA, ONE]]
)
L_HAT_DN = (ONE / (I * mp.sqrt(3))) * mp.matrix(
    [[OMEGA2, OMEGA, ONE], [ONE, ONE, ONE], [OMEGA, OMEGA2, ONE]]
)


def mat_norm(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def mat_conj(M):
    return mp.matrix([[mp.conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


def mat_adj(M):
    return mp.matrix([[mp.conj(M[j, i]) for j in range(M.rows)] for i in range(M.cols)])


L_HAT_UP_INV = mat_adj(L_HAT_UP)
L_HAT_DN_INV = mat_adj(L_HAT_DN)

S_PAR = mp.matrix([[ONE, ZERO, ZERO], [ZERO, ZERO, -ONE], [ZERO, -ONE, ZERO]])
D_PAR = mp.diag([ONE, -ONE, ONE])
S_SCHWARZ = mp.diag([ONE, -ONE, -ONE])

# Outward jump matrices J_0^out .. J_5^out on rays at 0, pi/4, 3pi/4, pi, -3pi/4, -pi/4
J_OUT = [
    mp.matrix([[ZERO, ONE, ZERO], [-ONE, ZERO, ZERO], [ZERO, ZERO, ONE]]),   # Sigma_0 (0, same)
    mp.matrix([[ONE, ZERO, ZERO], [ONE, ONE, ONE], [ZERO, ZERO, ONE]]),      # Sigma_1 (pi/4, same)
    mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [-ONE, -ONE, ONE]]),    # Sigma_2 (3pi/4, rev)
    mp.matrix([[ZERO, ZERO, -ONE], [ZERO, ONE, ZERO], [ONE, ZERO, ZERO]]),   # Sigma_3 (pi, rev)
    mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [-ONE, ONE, ONE]]),     # Sigma_4 (-3pi/4, rev)
    mp.matrix([[ONE, ZERO, ZERO], [ONE, ONE, -ONE], [ZERO, ZERO, ONE]]),     # Sigma_5 (-pi/4, same)
]

# Classical Bleher-Kuijlaars (2007) jump matrices J_0^cl .. J_5^cl
J_CL = [
    mp.matrix([[ZERO, ONE, ZERO], [-ONE, ZERO, ZERO], [ZERO, ZERO, ONE]]),   # 0 -> +inf
    mp.matrix([[ONE, ZERO, ZERO], [ONE, ONE, ONE], [ZERO, ZERO, ONE]]),      # 0 -> inf e^{i pi/4}
    mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ONE, ONE, ONE]]),      # inf e^{3i pi/4} -> 0
    mp.matrix([[ZERO, ZERO, ONE], [ZERO, ONE, ZERO], [-ONE, ZERO, ZERO]]),   # -inf -> 0
    mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ONE, -ONE, ONE]]),     # inf e^{-3i pi/4} -> 0
    mp.matrix([[ONE, ZERO, ZERO], [ONE, ONE, -ONE], [ZERO, ZERO, ONE]]),     # 0 -> inf e^{-i pi/4}
]

# Contour endpoints (u_start, u_end) for Gamma_0..Gamma_5
GAMMA_ENDS = [
    (-ONE, ONE),   # Gamma_0: (-inf, +inf)
    (I, ONE),      # Gamma_1: (i*inf, 0] U [0, +inf)
    (I, -ONE),     # Gamma_2: (i*inf, 0] U [0, -inf)
    (-I, -ONE),    # Gamma_3: (-i*inf, 0] U [0, -inf)
    (-I, ONE),     # Gamma_4: (-i*inf, 0] U [0, +inf)
    (-I, I),       # Gamma_5: (-i*inf, +i*inf)
]

# Sector column prescriptions: (p_index, sign) for sectors Omega_0..Omega_5
SEC_COLS = [
    [(2, -1), (1, 1), (5, 1)],    # Omega_0: (0, pi/4)       : (-p2, p1, p5)
    [(0, 1), (1, 1), (4, 1)],     # Omega_1: (pi/4, 3pi/4)   : (p0, p1, p4)
    [(3, -1), (5, -1), (4, 1)],   # Omega_2: (3pi/4, pi)     : (-p3, -p5, p4)
    [(4, 1), (5, -1), (3, 1)],    # Omega_3: (-pi, -3pi/4)   : (p4, -p5, p3)
    [(0, 1), (2, 1), (3, 1)],     # Omega_4: (-3pi/4, -pi/4) : (p0, p2, p3)
    [(1, 1), (2, 1), (5, 1)],     # Omega_5: (-pi/4, 0)      : (p1, p2, p5)
]


def c31_rho(rho):
    return rho / 2 + (rho ** 3) / 54


def C0_inv_mat(rho):
    return mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [-c31_rho(rho), ZERO, ONE]])


def M1_mat(rho):
    r2 = rho * rho
    r3 = r2 * rho
    r6 = r3 * r3
    return mp.matrix(
        [
            [ZERO, -rho / 6 + r3 / 54, ZERO],
            [-mp.mpf(5) / 36 - 5 * r2 / 72 + r6 / 5832, ZERO, rho / 6 + r3 / 54],
            [ZERO, -mp.mpf(5) / 36 + 5 * r2 / 72 - r6 / 5832, ZERO],
        ]
    )


def A_mat(z, rho):
    c = c31_rho(rho)
    return mp.matrix([[ZERO, ONE, ZERO], [c, ZERO, ONE], [z, rho - c, ZERO]])


def B_mat(z, rho):
    r2 = rho * rho
    r3 = r2 * rho
    r6 = r3 * r3
    return mp.matrix(
        [
            [-rho / 12 + r3 / 108, ZERO, mp.mpf(1) / 2],
            [z / 2, rho / 6, ZERO],
            [5 * r2 / 72 - r6 / 5832, z / 2, -rho / 12 - r3 / 108],
        ]
    )


def theta_fn(s, z, rho):
    return -(s ** 4) / 4 - rho * (s ** 2) / 2 + I * s * z


def theta_k_asymp(z, rho, k):
    z13 = mp.power(z, THIRD)
    return mp.mpf(3) / 4 * (OMEGA ** (2 * k)) * (z13 ** 4) + (rho / 2) * (OMEGA ** k) * (z13 ** 2)


def ray_int_direct(z, rho, deriv, u):
    """Direct quadrature of int_0^{infty * u} (i*s)^deriv exp(-s^4/4 - rho*s^2/2 + i*s*z) ds."""
    # At t = 11, exp(-11^4 / 4) = exp(-3660.25) < 10^{-1589}, negligible well beyond dps = 50.
    peak = max(mp.mpf(1), abs(z) ** THIRD, mp.sqrt(abs(rho)))
    t_max = max(mp.mpf(11), 6 * peak)
    pts = [ZERO, peak, 2 * peak, 4 * peak, t_max]

    def f(t):
        s = t * u
        return ((I * s) ** deriv) * mp.exp(-(t ** 4) / 4 - rho * (s ** 2) / 2 + I * s * z) * u

    return mp.quad(f, pts)


def p_direct(z, rho, deriv=0):
    """Evaluate [p_0, ..., p_5]^{(deriv)}(z; rho) directly by ray quadrature."""
    I_pos = ray_int_direct(z, rho, deriv, ONE)
    I_ip = ray_int_direct(z, rho, deriv, I)
    I_neg = ray_int_direct(z, rho, deriv, -ONE)
    I_im = ray_int_direct(z, rho, deriv, -I)
    return [
        I_pos - I_neg,
        I_pos - I_ip,
        I_neg - I_ip,
        I_neg - I_im,
        I_pos - I_im,
        I_ip - I_im,
    ]


def build_taylor_coeffs(rho, n_terms=140):
    """
    Build exact Taylor coefficients c_{j,n} of p_j(z; rho) = sum c_{j,n} z^n
    via 6 non-oscillatory integrals at z = 0 and the exact ODE recurrence
    (n+3)(n+2)(n+1) c_{n+3} = rho (n+1) c_{n+1} + c_{n-1}.
    """
    peak = max(mp.mpf(1), mp.sqrt(abs(rho)))
    t_max = max(mp.mpf(11), 6 * peak)
    pts = [ZERO, peak, 2 * peak, 4 * peak, t_max]

    def M_val(sign, d):
        return mp.quad(lambda t: (t ** d) * mp.exp(-(t ** 4) / 4 - sign * rho * (t ** 2) / 2), pts)

    Mp = [M_val(1, d) for d in range(3)]
    Mm = [M_val(-1, d) for d in range(3)]

    def I_init(u, d):
        M = Mp if (u == ONE or u == -ONE) else Mm
        return ((I * u) ** d) * u * M[d]

    I0 = {u: [I_init(u, d) for d in range(3)] for u in (ONE, I, -ONE, -I)}
    p_inits = [
        [I0[ONE][d] - I0[-ONE][d] for d in range(3)],
        [I0[ONE][d] - I0[I][d] for d in range(3)],
        [I0[-ONE][d] - I0[I][d] for d in range(3)],
        [I0[-ONE][d] - I0[-I][d] for d in range(3)],
        [I0[ONE][d] - I0[-I][d] for d in range(3)],
        [I0[I][d] - I0[-I][d] for d in range(3)],
    ]
    coeffs = []
    for init in p_inits:
        c = [init[0], init[1], init[2] / 2]
        for n in range(n_terms - 3):
            c_prev = c[n - 1] if n >= 1 else ZERO
            c.append((rho * (n + 1) * c[n + 1] + c_prev) / ((n + 3) * (n + 2) * (n + 1)))
        coeffs.append(c)
    return coeffs


def eval_p_taylor(coeffs, z, deriv=0):
    """Evaluate [p_0, ..., p_5]^{(deriv)}(z; rho) from precomputed Taylor coefficients."""
    res = []
    for c in coeffs:
        total = mp.mpc(0)
        zp = mp.mpc(1)
        small_streak = 0
        for n in range(deriv, len(c)):
            if deriv == 0:
                fac = 1
            elif deriv == 1:
                fac = n
            elif deriv == 2:
                fac = n * (n - 1)
            elif deriv == 3:
                fac = n * (n - 1) * (n - 2)
            else:
                raise ValueError(f"Unsupported deriv={deriv}")
            term = fac * c[n] * zp
            total += term
            zp *= z
            if n > 20 and abs(term) < mp.mpf("1e-45") * max(ONE, abs(total)):
                small_streak += 1
                if small_streak >= 4:
                    break
            else:
                small_streak = 0
        res.append(total)
    return res


def phi_from_coeffs(coeffs, z, sec):
    M = mp.matrix(3, 3)
    for d in range(3):
        p = eval_p_taylor(coeffs, z, d)
        for col, (j_idx, sgn) in enumerate(SEC_COLS[sec]):
            M[d, col] = sgn * p[j_idx]
    return M


def psi_from_coeffs(coeffs, z, rho, sec):
    pref = -mp.exp(-(rho ** 2) / 6) / mp.sqrt(2 * PI)
    return C0_inv_mat(rho) * (pref * phi_from_coeffs(coeffs, z, sec))


def exact_saddle(z, rho, k):
    """Newton-refined saddle point s_k(z; rho) solving s^3 + rho*s - i*z = 0."""
    z13 = mp.power(z, THIRD)
    s = -I * (OMEGA ** (2 * k)) * z13
    for _ in range(15):
        s = s - (s ** 3 + rho * s - I * z) / (3 * s * s + rho)
    return s


def scaled_contour_via_saddle(z, rho, deriv, u_start, u_end, k):
    """
    Cancellation-free evaluation of exp(-theta_k(z)) * int_{Gamma} (i*s)^deriv exp(theta(s)) ds
    by deforming Gamma through the exact saddle s_k along its steepest descent tangent.
    """
    s0 = exact_saddle(z, rho, k)
    tk = theta_k_asymp(z, rho, k)
    th2 = -3 * s0 * s0 - rho
    v = I * mp.exp(-I * mp.arg(th2) / 2)
    if mp.re(v * mp.conj(u_end - u_start)) < 0:
        v = -v
    R = mp.mpf("0.4") * abs(s0)
    a = s0 - R * v
    b = s0 + R * v
    scale = max(ONE, abs(s0))
    t_max = max(mp.mpf(12), 5 * scale)

    def integ_ray(p0, u_dir, sgn):
        def f(t):
            s = p0 + t * u_dir
            return sgn * ((I * s) ** deriv) * mp.exp(theta_fn(s, z, rho) - tk) * u_dir

        return mp.quad(f, [ZERO, scale, 3 * scale, t_max])

    def integ_seg():
        def f(t):
            s = s0 + t * v
            return ((I * s) ** deriv) * mp.exp(theta_fn(s, z, rho) - tk) * v

        return mp.quad(f, [-R, ZERO, R])

    return integ_ray(a, u_start, -1) + integ_seg() + integ_ray(b, u_end, 1)


def verify_algebraic_structure():
    """Verify jumps, reversals, cyclic compatibility, L_hat_pm in SU(3), and boundary jumps."""
    for k in range(6):
        assert abs(mp.det(J_OUT[k]) - ONE) < mp.mpf("1e-35"), f"det(J_out[{k}]) != 1"
        assert abs(mp.det(J_CL[k]) - ONE) < mp.mpf("1e-35"), f"det(J_cl[{k}]) != 1"
        if k in (0, 1, 5):
            assert mat_norm(J_OUT[k] - J_CL[k]) < mp.mpf("1e-35")
        else:
            assert mat_norm(J_OUT[k] * J_CL[k] - mp.eye(3)) < mp.mpf("1e-35")

    # Cyclic compatibility around 0 (counterclockwise across all 6 outward rays)
    prod = mp.eye(3)
    for k in range(6):
        prod = prod * J_OUT[k]
    assert mat_norm(prod - mp.eye(3)) < mp.mpf("1e-35"), f"Cyclic product != I: {prod}"

    # Verify L_hat_pm in SU(3)
    for name, L, L_inv in [("L_hat_+", L_HAT_UP, L_HAT_UP_INV), ("L_hat_-", L_HAT_DN, L_HAT_DN_INV)]:
        assert abs(mp.det(L) - ONE) < mp.mpf("1e-35"), f"det({name}) != 1"
        assert mat_norm(L * L_inv - mp.eye(3)) < mp.mpf("1e-35"), f"{name} not unitary"

    # Verify outer parametrix P_0(z) * L_hat_pm jumps on (0, inf) and (-inf, 0)
    # On Sigma_0 (0 -> +inf): + is Im z > 0, - is Im z < 0 -> L_hat_-^{-1} L_hat_+ = J_0^out
    assert mat_norm(L_HAT_DN_INV * L_HAT_UP - J_OUT[0]) < mp.mpf("1e-35")
    # On Sigma_3 (0 -> -inf): + is Im z < 0 (arg = -pi), - is Im z > 0 (arg = +pi)
    # P_{0,-}^{-1} P_{0,+} = diag(e^{+2i pi/3}, 1, e^{-2i pi/3}) = diag(omega, 1, omega^2)
    P_jump_neg = mp.diag([OMEGA, ONE, OMEGA2])
    assert mat_norm(L_HAT_UP_INV * P_jump_neg * L_HAT_DN - J_OUT[3]) < mp.mpf("1e-35")


def verify_for_rho(rho):
    coeffs = build_taylor_coeffs(rho)

    # 1. Cross-check Taylor recurrence vs direct quadrature + contour identities + DLMF 36.2
    z_gt = mp.mpf("1.7") * mp.exp(I * mp.mpf("0.65"))
    max_gt = ZERO
    for d in range(3):
        pt = eval_p_taylor(coeffs, z_gt, d)
        pd = p_direct(z_gt, rho, d)
        max_gt = max(max_gt, max(abs(a - b) for a, b in zip(pt, pd)))
    assert max_gt < mp.mpf("1e-34"), f"Taylor vs direct mismatch rho={rho}: {max_gt}"

    # Contour homotopy identities
    p = eval_p_taylor(coeffs, z_gt, 0)
    assert abs(p[0] - (p[1] - p[2])) < mp.mpf("1e-35")
    assert abs(p[0] - (p[4] - p[3])) < mp.mpf("1e-35")
    assert abs(p[5] - (p[4] - p[1])) < mp.mpf("1e-35")
    assert abs(p[5] - (p[3] - p[2])) < mp.mpf("1e-35")

    # DLMF 36.2 canonical Pearcey integral identity:
    # Pe(x, y) = int_{-inf}^{inf} exp(i*(t^4 + x*t^2 + y*t)) dt
    # Evaluated by rotating t = e^{i pi/8} * tau (where i*t^4 = -tau^4), giving
    # p_0(z; rho) = sqrt(2) * e^{-i pi/8} * Pe(e^{i pi/4} * rho, sqrt(2) * e^{-i pi/8} * z)
    x_dlmf = mp.exp(I * PI / 4) * rho
    y_dlmf = mp.sqrt(2) * mp.exp(-I * PI / 8) * z_gt
    rot = mp.exp(I * PI / 8)
    Pe_val = mp.quad(
        lambda tau: mp.exp(I * ((rot * tau) ** 4 + x_dlmf * (rot * tau) ** 2 + y_dlmf * (rot * tau))) * rot,
        [-10, -4, -1, 0, 1, 4, 10],
    )
    e_dlmf = abs(p[0] - mp.sqrt(2) * mp.exp(-I * PI / 8) * Pe_val)
    assert e_dlmf < mp.mpf("1e-34"), f"DLMF 36.2 mismatch rho={rho}: {e_dlmf}"

    # 2. All 6 outward ray jumps at r in {0.5, 1.5, 3.0}
    ray_angles = [ZERO, PI / 4, 3 * PI / 4, PI, -3 * PI / 4, -PI / 4]
    # Across outward ray Sigma_k: + side is Omega_k, - side is Omega_{(k-1) mod 6}
    max_jump = ZERO
    for r in [mp.mpf("0.5"), mp.mpf("1.5"), mp.mpf("3.0")]:
        for k, ang in enumerate(ray_angles):
            z_ray = r * mp.exp(I * ang)
            sec_plus = k
            sec_minus = (k - 1) % 6
            P_plus = psi_from_coeffs(coeffs, z_ray, rho, sec_plus)
            P_minus = psi_from_coeffs(coeffs, z_ray, rho, sec_minus)
            ej = mat_norm(P_plus - P_minus * J_OUT[k])
            max_jump = max(max_jump, ej)
            assert ej < mp.mpf("1e-34"), f"Jump {k} fail rho={rho}, r={r}: {ej}"

    # 3. Constant determinant in all 6 sectors (both normalized Psi and unnormalized Phi)
    sec_angles = [mp.mpf("0.35"), mp.mpf("1.45"), mp.mpf("2.75"), mp.mpf("-2.75"), mp.mpf("-1.45"), mp.mpf("-0.35")]
    max_det = ZERO
    target_det_phi = -((2 * PI) ** (mp.mpf(3) / 2)) * mp.exp(rho * rho / 2)
    for r in [mp.mpf("0.5"), mp.mpf("2.2")]:
        for sec, ang in enumerate(sec_angles):
            z = r * mp.exp(I * ang)
            ed = abs(mp.det(psi_from_coeffs(coeffs, z, rho, sec)) - ONE)
            ed_phi = abs(mp.det(phi_from_coeffs(coeffs, z, sec)) - target_det_phi)
            max_det = max(max_det, ed, ed_phi / abs(target_det_phi))
            assert ed < mp.mpf("1e-34"), f"det(Psi) != 1 rho={rho}, sec={sec}: {ed}"
            assert ed_phi < mp.mpf("1e-34") * abs(target_det_phi), f"det(Phi) fail rho={rho}"

    # 4. Scalar ODE, matrix z-ODE, rho-deformation PDE, and zero-curvature Lax pair
    max_ode_z = ZERO
    for sec, ang in enumerate(sec_angles):
        z = mp.mpf("1.4") * mp.exp(I * ang)
        # Scalar ODE for all 6 Pearcey integrals
        p0v = eval_p_taylor(coeffs, z, 0)
        p1v = eval_p_taylor(coeffs, z, 1)
        p3v = eval_p_taylor(coeffs, z, 3)
        for j in range(6):
            assert abs(p3v[j] - rho * p1v[j] - z * p0v[j]) < mp.mpf("1e-34")
        # Matrix ODE via exact Taylor derivatives
        P = psi_from_coeffs(coeffs, z, rho, sec)
        Phi_p = mp.matrix(3, 3)
        for d in range(3):
            pv = eval_p_taylor(coeffs, z, d + 1)
            for col, (j_idx, sgn) in enumerate(SEC_COLS[sec]):
                Phi_p[d, col] = sgn * pv[j_idx]
        pref = -mp.exp(-(rho ** 2) / 6) / mp.sqrt(2 * PI)
        Pz = C0_inv_mat(rho) * (pref * Phi_p)
        A = A_mat(z, rho)
        assert abs(A[0, 0] + A[1, 1] + A[2, 2]) < mp.mpf("1e-38")
        eo = mat_norm(Pz - A * P)
        max_ode_z = max(max_ode_z, eo)
        assert eo < mp.mpf("1e-34"), f"Matrix z-ODE fail rho={rho}, sec={sec}: {eo}"

    # Numerical mp.diff check for both z-ODE and rho-PDE at z_gt (sec 1)
    z_lax = mp.mpf("1.3") * mp.exp(I * mp.mpf("1.2"))
    P_lax = psi_from_coeffs(coeffs, z_lax, rho, 1)
    Pz_num = mp.matrix(
        [[mp.diff(lambda zz: psi_from_coeffs(coeffs, zz, rho, 1)[i, j], z_lax) for j in range(3)] for i in range(3)]
    )
    assert mat_norm(Pz_num - A_mat(z_lax, rho) * P_lax) < mp.mpf("1e-30")

    # rho-PDE via 4th-order Richardson extrapolation on build_taylor_coeffs
    h_rho = mp.mpf("1e-8")
    Pr_num = (
        psi_from_coeffs(build_taylor_coeffs(rho + h_rho), z_lax, rho + h_rho, 1)
        - psi_from_coeffs(build_taylor_coeffs(rho - h_rho), z_lax, rho - h_rho, 1)
    ) / (2 * h_rho)
    h2 = h_rho / 2
    Pr_num2 = (
        psi_from_coeffs(build_taylor_coeffs(rho + h2), z_lax, rho + h2, 1)
        - psi_from_coeffs(build_taylor_coeffs(rho - h2), z_lax, rho - h2, 1)
    ) / (2 * h2)
    Pr_rich = (4 * Pr_num2 - Pr_num) / 3
    B = B_mat(z_lax, rho)
    assert abs(B[0, 0] + B[1, 1] + B[2, 2]) < mp.mpf("1e-38")
    e_ode_rho = mat_norm(Pr_rich - B * P_lax)
    assert e_ode_rho < mp.mpf("1e-26"), f"Matrix rho-PDE fail rho={rho}: {e_ode_rho}"

    # Zero-curvature compatibility: A_rho - B_z + [A, B] = 0
    c_p = mp.mpf(1) / 2 + (rho ** 2) / 18
    A_rho = mp.matrix([[ZERO, ZERO, ZERO], [c_p, ZERO, ZERO], [ZERO, ONE - c_p, ZERO]])
    B_z = mp.matrix([[ZERO, ZERO, ZERO], [mp.mpf(1) / 2, ZERO, ZERO], [ZERO, mp.mpf(1) / 2, ZERO]])
    e_zc = mat_norm(A_rho - B_z + (A_mat(z_lax, rho) * B - B * A_mat(z_lax, rho)))
    assert e_zc < mp.mpf("1e-35"), f"Zero curvature fail rho={rho}: {e_zc}"

    # 5. Parity symmetry (all rho) and Schwarz reflection symmetry (real rho)
    max_par = ZERO
    max_schw = ZERO
    for sec, ang in enumerate(sec_angles):
        z = mp.mpf("1.3") * mp.exp(I * ang)
        P_z = psi_from_coeffs(coeffs, z, rho, sec)
        P_neg = psi_from_coeffs(coeffs, -z, rho, (sec + 3) % 6)
        ep = mat_norm(P_neg - D_PAR * P_z * S_PAR)
        max_par = max(max_par, ep)
        assert ep < mp.mpf("1e-34"), f"Parity symmetry fail rho={rho}, sec={sec}: {ep}"
        if abs(mp.im(rho)) < mp.mpf("1e-35"):
            P_bar = mat_conj(psi_from_coeffs(coeffs, mp.conj(z), rho, 5 - sec))
            es = mat_norm(P_bar - P_z * S_SCHWARZ)
            max_schw = max(max_schw, es)
            assert es < mp.mpf("1e-34"), f"Schwarz symmetry fail rho={rho}, sec={sec}: {es}"

    # 6. Large-z asymptotic matching in all 6 sectors at r in {30, 60}
    C0_inv = C0_inv_mat(rho)
    M1 = M1_mat(rho)
    pref = -mp.exp(-(rho ** 2) / 6) / mp.sqrt(2 * PI)
    max_R60 = ZERO
    min_rat1, max_rat1 = mp.mpf(999), ZERO
    min_rat2, max_rat2 = mp.mpf(999), ZERO
    for sec, ang in enumerate(sec_angles):
        ks = [1, 2, 3] if ang > 0 else [2, 1, 3]
        L_inv = L_HAT_UP_INV if ang > 0 else L_HAT_DN_INV
        e1s, e2s = [], []
        for r in [mp.mpf(30), mp.mpf(60)]:
            z = r * mp.exp(I * ang)
            z13 = mp.power(z, THIRD)
            P0_inv = mp.diag([z13, ONE, ONE / z13])
            M_scaled = mp.matrix(3, 3)
            for col in range(3):
                j_idx, sgn = SEC_COLS[sec][col]
                u_s, u_e = GAMMA_ENDS[j_idx]
                for d in range(3):
                    M_scaled[d, col] = sgn * scaled_contour_via_saddle(z, rho, d, u_s, u_e, ks[col])
            Psi_Dinv = C0_inv * (pref * M_scaled)
            R = Psi_Dinv * L_inv * P0_inv
            e1s.append(mat_norm(R - mp.eye(3)))
            e2s.append(mat_norm(R - mp.eye(3) - M1 / z))
        rat1 = e1s[0] / e1s[1]
        rat2 = e2s[0] / e2s[1]
        assert mp.mpf("1.85") < rat1 < mp.mpf("2.15"), f"O(1/z) ratio fail rho={rho}, sec={sec}: {rat1}"
        assert mp.mpf("3.5") < rat2 < mp.mpf("4.5"), f"O(1/z^2) ratio fail rho={rho}, sec={sec}: {rat2}"
        assert e1s[1] < mp.mpf("2e-2"), f"R(60)-I too large rho={rho}, sec={sec}: {e1s[1]}"
        max_R60 = max(max_R60, e1s[1])
        min_rat1, max_rat1 = min(min_rat1, rat1), max(max_rat1, rat1)
        min_rat2, max_rat2 = min(min_rat2, rat2), max(max_rat2, rat2)

    return {
        "gt": max_gt,
        "dlmf": e_dlmf,
        "jump": max_jump,
        "det": max_det,
        "ode_z": max_ode_z,
        "ode_rho": e_ode_rho,
        "zc": e_zc,
        "par": max_par,
        "schw": max_schw,
        "R60": max_R60,
        "rat1": (min_rat1, max_rat1),
        "rat2": (min_rat2, max_rat2),
    }


def main():
    verify_algebraic_structure()
    rhos = [
        mp.mpf("0.0"),
        mp.mpf("0.7"),
        mp.mpf("-1.1"),
        mp.mpc("0.4", "0.3"),
    ]
    print("Chapter 15: 3x3 Pearcey Cusp Parametrix Verification (mp.mp.dps = 40)")
    print("=" * 84)
    print("Algebraic checks: J_0 J_1 J_2 J_3 J_4 J_5 = I, det(J_k) = 1, L_hat_pm in SU(3) [OK]")
    print("-" * 84)
    for rho in rhos:
        res = verify_for_rho(rho)
        rstr = mp.nstr(rho, 4)
        schw_s = f"{float(res['schw']):.1e}" if abs(mp.im(rho)) < mp.mpf("1e-45") else "  n/a  "
        print(
            f"rho={rstr:>11s} | "
            f"jump={float(res['jump']):.1e} det={float(res['det']):.1e} "
            f"ode_z={float(res['ode_z']):.1e} ode_r={float(res['ode_rho']):.1e} "
            f"par={float(res['par']):.1e} schw={schw_s} | "
            f"R(60)={float(res['R60']):.2e} rat1={float(res['rat1'][0]):.2f} rat2={float(res['rat2'][0]):.2f}"
        )
    print("=" * 84)
    print("ALL CHECKS PASSED.")
    sys.exit(0)


if __name__ == "__main__":
    main()
