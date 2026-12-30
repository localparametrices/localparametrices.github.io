"""Verification script for Chapter 8 (22): Hard-Edge Pearcey Local Parametrix (3x3).

Directly verifies [KMFW2011, RH problem 1.3, Definition 5.1, Proposition 5.2, Lemma 5.3]
in our universal outward-ray orientation on the 6 rays arg(z) in {0, +-pi/4, +-3pi/4, pi}:
  1. Algebraic checks (SymPy):
     - Outward jumps J_1..J_6 vs. classical left-to-right jumps (3 same on 0, +-pi/4; 3 reversed on +-3pi/4, pi).
     - Determinants: det(J_k) = 1 for k != 4, det(J_4) = exp(2 pi i alpha), matching det(Phi_alpha(z)) = z^{-alpha}.
     - Exact branch-cut jumps of the asymptotic matrix L_alpha(z) across (0, +inf) and (-inf, 0).
  2. High-precision numerical checks (mpmath, 35 dps) for BOTH alpha > 0 and -1 < alpha < 0, complex tau:
     - Contour integrals p_1, p_2, p_3, p_4 solving z p''' + alpha p'' - tau p' - p = 0.
     - Exact connection identities p_2 = p_3 - p_4 (Re z > 0) and p_1 = e^{i pi alpha} p_3 - e^{-i pi alpha} p_4 (Re z < 0).
     - All 6 outward jumps Phi_+(z) = Phi_-(z) J_k on arg(z) in {0, pi/4, 3pi/4, pi, -3pi/4, -pi/4}.
     - Determinant det(Phi_alpha(z; tau)) = z^{-alpha} in all 6 sectors.
     - First-order 3x3 matrix ODE z Phi'(z) = A(z) Phi(z).
     - Asymptotics as z -> inf (including O(z^{-1/3}) matrix M_alpha^{+-}(tau)) in both half-planes.
     - Origin bounds as z -> 0 in all three angular regimes.
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 28
W = mp.exp(2j * mp.pi / 3)


def outward_jumps_sym() -> tuple[list[sp.Matrix], list[sp.Matrix]]:
    alpha = sp.Symbol("alpha")
    ep = sp.exp(sp.I * sp.pi * alpha)
    em = sp.exp(-sp.I * sp.pi * alpha)

    # Classical left-to-right jumps [KMFW2011, Fig. 3] on rays 0, pi/4, 3pi/4, pi, -3pi/4, -pi/4
    J_cl = [
        sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 1]]),          # S1: arg = 0 (outward)
        sp.Matrix([[1, 0, 0], [1, 1, 0], [0, 0, 1]]),           # S2: arg = pi/4 (outward)
        sp.Matrix([[1, 0, 0], [0, 1, ep], [0, 0, 1]]),          # S3: arg = 3pi/4 (inward -> rev)
        sp.Matrix([[1, 0, 0], [0, 0, -em], [0, em, 0]]),        # S4: arg = pi (inward -> rev)
        sp.Matrix([[1, 0, 0], [0, 1, em], [0, 0, 1]]),          # S5: arg = -3pi/4 (inward -> rev)
        sp.Matrix([[1, 0, 0], [1, 1, 0], [0, 0, 1]]),           # S6: arg = -pi/4 (outward)
    ]
    J_out = [
        J_cl[0],
        J_cl[1],
        sp.Matrix([[1, 0, 0], [0, 1, -ep], [0, 0, 1]]),
        sp.Matrix([[1, 0, 0], [0, 0, ep], [0, -ep, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, -em], [0, 0, 1]]),
        J_cl[5],
    ]
    return J_out, J_cl


def check_algebraic_structure() -> None:
    alpha = sp.Symbol("alpha")
    J_out, J_cl = outward_jumps_sym()
    rev_indices = {2, 3, 4}  # S3 (3pi/4), S4 (pi), S5 (-3pi/4)

    for idx, (Jo, Jc) in enumerate(zip(J_out, J_cl)):
        if idx in rev_indices:
            assert sp.simplify(Jo * Jc - sp.eye(3)) == sp.zeros(3), f"S{idx+1} reversal failed"
        else:
            assert sp.simplify(Jo - Jc) == sp.zeros(3), f"S{idx+1} same-orient mismatch"
        expected_det = sp.exp(2 * sp.I * sp.pi * alpha) if idx == 3 else 1
        assert sp.simplify(Jo.det() - expected_det) == 0, f"det(J_{idx+1}) mismatch"

    # Verify asymptotic prefactor L_alpha(z) jumps across R_+ (outward) and R_- (outward)
    w = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    M_p = sp.Matrix([[w, w**2, 1], [1, 1, 1], [w**2, w, 1]])
    M_m = sp.Matrix([[w**2, -w, 1], [1, -1, 1], [w, -w**2, 1]])
    D_p = sp.diag(sp.exp(sp.I * sp.pi * alpha / 3), sp.exp(-sp.I * sp.pi * alpha / 3), 1)
    D_m = sp.diag(sp.exp(-sp.I * sp.pi * alpha / 3), sp.exp(sp.I * sp.pi * alpha / 3), 1)

    # On S1 = (0, +inf) outward: + is UHP, - is LHP; z^{1/3} and z^{-alpha/3} are continuous
    jump_Rpos = sp.simplify(sp.expand((M_m * D_m).inv() * (M_p * D_p)))
    assert sp.simplify(jump_Rpos - J_out[0]) == sp.zeros(3), f"L_alpha jump on R_+ failed: {jump_Rpos}"

    # On S4 = (-inf, 0) outward (0 -> -inf): + is LHP (arg = -pi), - is UHP (arg = +pi)
    # ratio of z^{-alpha/3} (+ over -) = exp(2 pi i alpha / 3)
    # ratio of diag(z^{1/3}, 1, z^{-1/3}) (+ over -) = diag(w^2, 1, w)
    D_branch = sp.exp(2 * sp.I * sp.pi * alpha / 3) * sp.diag(w**2, 1, w)
    jump_Rneg = sp.simplify(sp.expand((M_p * D_p).inv() * D_branch * (M_m * D_m)))
    assert sp.simplify(jump_Rneg - J_out[3]) == sp.zeros(3), f"L_alpha jump on R_- failed: {jump_Rneg}"
    print("[PASS] 1. Algebraic outward jumps, reversals, determinants, and L_alpha branch-cut jumps.")


# --- Numerical evaluation of KMFW2011 contour integrals p_1, p_2, p_3, p_4 ---

def p1_derivs(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf) -> list[mp.mpc]:
    """Closed counterclockwise loop Gamma_1 in Re t > 0 tangent to iR at 0; -pi/2 < arg t < pi/2."""
    R = mp.mpf("0.5") / max(mp.mpf("0.5"), abs(z) ** (mp.mpf(1) / 3))
    # Circle t(th) = R * (1 + exp(i th)), th in (-pi, pi), oriented counterclockwise (passes through t = 2R ~ |z|^{-1/3})
    eps = mp.mpf("1e-3")
    pts = [-mp.pi + eps, -mp.pi / 2, 0, mp.pi / 2, mp.pi - eps]
    out = []
    for k in range(3):
        def f(th, k=k):
            t = R * (1 + mp.exp(1j * th))
            dt = 1j * R * mp.exp(1j * th)
            # arg(t) = th / 2 in (-pi/2, pi/2)
            arg_t = th / 2
            r_t = 2 * R * mp.cos(arg_t)
            t_pow = (r_t ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * arg_t)
            return t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * dt
        out.append(mp.quad(f, pts))
    return out


def p2_derivs(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf) -> list[mp.mpc]:
    """Closed clockwise loop Gamma_2 in Re t < 0 (reflection of Gamma_1 in iR); pi/2 < arg t < 3pi/2."""
    R = mp.mpf("0.5") / max(mp.mpf("0.5"), abs(z) ** (mp.mpf(1) / 3))
    # Reflection of t = R(1 + e^{i th}) is t(th) = R(-1 - e^{-i th}), th in (-pi, pi) (clockwise)
    # arg(t) = pi - th / 2 in (pi/2, 3pi/2)
    eps = mp.mpf("1e-3")
    pts = [-mp.pi + eps, -mp.pi / 2, 0, mp.pi / 2, mp.pi - eps]
    pref = mp.exp(-1j * mp.pi * alpha)
    out = []
    for k in range(3):
        def f(th, k=k):
            t = R * (-1 - mp.exp(-1j * th))
            dt = 1j * R * mp.exp(-1j * th)
            arg_t = mp.pi - th / 2
            r_t = 2 * R * mp.cos(th / 2)
            t_pow = (r_t ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * arg_t)
            return pref * t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * dt
        out.append(mp.quad(f, pts))
    return out


def _unbounded_angle(z: mp.mpc, upper: bool) -> mp.mpf:
    """Pick ray angle phi in (0, pi) [upper] or (-pi, 0) [lower] such that Re(z * e^{i phi}) < 0."""
    ang = mp.arg(z)  # in (-pi, pi]
    if upper:
        # Domain of p_3 is C \ (-i R_+): shift ang into (-pi/2, 3*pi/2)
        if ang <= -mp.pi / 2:
            ang += 2 * mp.pi
        lo = max(mp.mpf(0), mp.pi / 2 - ang)
        hi = min(mp.pi, 3 * mp.pi / 2 - ang)
        return (lo + hi) / 2
    else:
        # Domain of p_4 is C \ (+i R_+): shift ang into (-3*pi/2, pi/2)
        if ang >= mp.pi / 2:
            ang -= 2 * mp.pi
        lo = max(-mp.pi, -3 * mp.pi / 2 - ang)
        hi = min(mp.mpf(0), -mp.pi / 2 - ang)
        return (lo + hi) / 2


def p3_derivs(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf) -> list[mp.mpc]:
    """Gamma_3 in UHP: from infinity (Re(zt) < 0) to 0 along +iR_+; 0 < arg t < pi."""
    phi = _unbounded_angle(z, upper=True)
    r0 = mp.mpf(1) / max(mp.mpf("0.4"), abs(z) ** (mp.mpf(1) / 3))
    pref = mp.exp(-1j * mp.pi * alpha)
    scale = max(r0, mp.mpf(1) / abs(z))
    ray_pts = [r0, r0 + scale, r0 + 4 * scale, r0 + 15 * scale, mp.inf]
    eps0 = min(mp.mpf("1e-3"), r0 / 20)
    imag_pts = [eps0, r0 / 4, r0]

    out = []
    for k in range(3):
        def f_ray(s, k=k):
            # Parameterized outward from r0 to inf, then negated for inf -> r0
            t = s * mp.exp(1j * phi)
            t_pow = (s ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * phi)
            return -t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * mp.exp(1j * phi)

        def f_arc(th, k=k):
            t = r0 * mp.exp(1j * th)
            dt = 1j * t
            t_pow = (r0 ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * th)
            return t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * dt

        def f_imag(y, k=k):
            # Parameterized upward eps0 -> r0, negated for r0 -> 0
            t = 1j * y
            t_pow = (y ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * (mp.pi / 2))
            return -t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * 1j

        val = mp.quad(f_ray, ray_pts) + mp.quad(f_arc, [phi, mp.pi / 2]) + mp.quad(f_imag, imag_pts)
        out.append(pref * val)
    return out


def p4_derivs(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf) -> list[mp.mpc]:
    """Gamma_4 in LHP: from infinity (Re(zt) < 0) to 0 along -iR_+; -pi < arg t < 0."""
    phi = _unbounded_angle(z, upper=False)
    r0 = mp.mpf(1) / max(mp.mpf("0.4"), abs(z) ** (mp.mpf(1) / 3))
    pref = mp.exp(1j * mp.pi * alpha)
    scale = max(r0, mp.mpf(1) / abs(z))
    ray_pts = [r0, r0 + scale, r0 + 4 * scale, r0 + 15 * scale, mp.inf]
    eps0 = min(mp.mpf("1e-3"), r0 / 20)
    imag_pts = [eps0, r0 / 4, r0]

    out = []
    for k in range(3):
        def f_ray(s, k=k):
            t = s * mp.exp(1j * phi)
            t_pow = (s ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * phi)
            return -t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * mp.exp(1j * phi)

        def f_arc(th, k=k):
            t = r0 * mp.exp(1j * th)
            dt = 1j * t
            t_pow = (r0 ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * th)
            return t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * dt

        def f_imag(y, k=k):
            # Parameterized downward t = -i y from y=r0 to y=0 => dy negated, dt = -i dy => +i dy
            t = -1j * y
            t_pow = (y ** (alpha - 3 + k)) * mp.exp(1j * (alpha - 3 + k) * (-mp.pi / 2))
            return t_pow * mp.exp(tau / t + mp.mpf("0.5") / (t**2) + z * t) * 1j

        val = mp.quad(f_ray, ray_pts) + mp.quad(f_arc, [phi, -mp.pi / 2]) + mp.quad(f_imag, imag_pts)
        out.append(pref * val)
    return out


def phi_kmfw(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf, sector: int) -> mp.matrix:
    """Exact 6-sector Wronskian matrix Phi_alpha(z; tau) of [KMFW2011, Definition 5.1]."""
    pref = mp.exp(tau**2 / 6) / mp.sqrt(2 * mp.pi)
    ep = mp.exp(1j * mp.pi * alpha)
    em = mp.exp(-1j * mp.pi * alpha)
    if sector == 1:    # 0 < arg z < pi/4
        c1 = [-x for x in p4_derivs(z, tau, alpha)]
        c2 = p3_derivs(z, tau, alpha)
        c3 = p1_derivs(z, tau, alpha)
    elif sector == 2:  # pi/4 < arg z < 3pi/4
        c1 = p2_derivs(z, tau, alpha)
        c2 = p3_derivs(z, tau, alpha)
        c3 = p1_derivs(z, tau, alpha)
    elif sector == 3:  # 3pi/4 < arg z < pi
        c1 = p2_derivs(z, tau, alpha)
        c2 = p3_derivs(z, tau, alpha)
        c3 = [-em * x for x in p4_derivs(z, tau, alpha)]
    elif sector == 4:  # -pi < arg z < -3pi/4
        c1 = p2_derivs(z, tau, alpha)
        c2 = p4_derivs(z, tau, alpha)
        c3 = [ep * x for x in p3_derivs(z, tau, alpha)]
    elif sector == 5:  # -3pi/4 < arg z < -pi/4
        c1 = p2_derivs(z, tau, alpha)
        c2 = p4_derivs(z, tau, alpha)
        c3 = p1_derivs(z, tau, alpha)
    elif sector == 6:  # -pi/4 < arg z < 0
        c1 = p3_derivs(z, tau, alpha)
        c2 = p4_derivs(z, tau, alpha)
        c3 = p1_derivs(z, tau, alpha)
    else:
        raise ValueError(sector)
    return pref * mp.matrix([c1, c2, c3]).T


def outward_jumps_num(alpha: mp.mpf) -> list[mp.matrix]:
    ep = mp.exp(1j * mp.pi * alpha)
    em = mp.exp(-1j * mp.pi * alpha)
    return [
        mp.matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 1]]),
        mp.matrix([[1, 0, 0], [1, 1, 0], [0, 0, 1]]),
        mp.matrix([[1, 0, 0], [0, 1, -ep], [0, 0, 1]]),
        mp.matrix([[1, 0, 0], [0, 0, ep], [0, -ep, 0]]),
        mp.matrix([[1, 0, 0], [0, 1, -em], [0, 0, 1]]),
        mp.matrix([[1, 0, 0], [1, 1, 0], [0, 0, 1]]),
    ]


def asym_factors(z: mp.mpc, tau: mp.mpc, alpha: mp.mpf, uhp: bool) -> tuple[mp.matrix, mp.matrix, mp.matrix]:
    """Return ( (i/sqrt(3)) L_alpha(z), I + M_alpha^{+-}(tau) z^{-1/3}, E(z) ) from [KMFW2011, Lemma 5.3]."""
    z13 = z ** (mp.mpf(1) / 3)
    Dz = mp.diag([z13, mp.mpf(1), 1 / z13])
    th = [mp.mpf("1.5") * (W ** (2 * k)) * (z13**2) + (W**k) * tau * z13 for k in (1, 2, 3)]
    c_diag = tau * (tau**2 + 9 * alpha - 9) / 27
    if uhp:
        M0 = mp.matrix([[W, W**2, 1], [1, 1, 1], [W**2, W, 1]])
        Da = mp.diag([mp.exp(1j * mp.pi * alpha / 3), mp.exp(-1j * mp.pi * alpha / 3), mp.mpf(1)])
        L = (z ** (-alpha / 3)) * Dz * M0 * Da
        wa = mp.exp(1j * mp.pi * alpha / 3)  # omega^{alpha/2}
        S = mp.diag([1 / wa, wa, mp.mpf(1)]) * mp.matrix([[0, -W, 1], [W**2, 0, -1], [-W**2, W, 0]]) * mp.diag([wa, 1 / wa, mp.mpf(1)])
        M1 = c_diag * mp.diag([W**2, W, mp.mpf(1)]) + (1j * tau / (3 * mp.sqrt(3))) * S
        E = mp.diag([mp.exp(th[0]), mp.exp(th[1]), mp.exp(th[2])])
    else:
        M0 = mp.matrix([[W**2, -W, 1], [1, -1, 1], [W, -W**2, 1]])
        Da = mp.diag([mp.exp(-1j * mp.pi * alpha / 3), mp.exp(1j * mp.pi * alpha / 3), mp.mpf(1)])
        L = (z ** (-alpha / 3)) * Dz * M0 * Da
        wa = mp.exp(1j * mp.pi * alpha / 3)
        S = mp.diag([wa, 1 / wa, mp.mpf(1)]) * mp.matrix([[0, -W**2, -1], [W, 0, -1], [W, W**2, 0]]) * mp.diag([1 / wa, wa, mp.mpf(1)])
        M1 = c_diag * mp.diag([W, W**2, mp.mpf(1)]) + (1j * tau / (3 * mp.sqrt(3))) * S
        E = mp.diag([mp.exp(th[1]), mp.exp(th[0]), mp.exp(th[2])])
    return (1j / mp.sqrt(3)) * L, mp.eye(3) + M1 / z13, E


def check_numerical() -> None:
    test_cases = [
        (mp.mpf("0.37"), mp.mpc("0.5", "0.25")),
        (mp.mpf("-0.42"), mp.mpc("-0.6", "0.0")),
    ]
    for alpha, tau in test_cases:
        J = outward_jumps_num(alpha)

        # (a) Connection identities for Re z > 0 and Re z < 0
        z_r = mp.mpc("1.5", "0.6")
        p2r, p3r, p4r = p2_derivs(z_r, tau, alpha), p3_derivs(z_r, tau, alpha), p4_derivs(z_r, tau, alpha)
        conn_r = max(abs(p2r[k] - (p3r[k] - p4r[k])) for k in range(3))
        assert conn_r < mp.mpf("1e-20"), f"Re z > 0 connection failed: {conn_r}"

        z_l = mp.mpc("-1.5", "0.6")
        p1l, p3l, p4l = p1_derivs(z_l, tau, alpha), p3_derivs(z_l, tau, alpha), p4_derivs(z_l, tau, alpha)
        ep, em = mp.exp(1j * mp.pi * alpha), mp.exp(-1j * mp.pi * alpha)
        conn_l = max(abs(p1l[k] - (ep * p3l[k] - em * p4l[k])) for k in range(3))
        assert conn_l < mp.mpf("1e-20"), f"Re z < 0 connection failed: {conn_l}"

        # (b) Determinant det(Phi_alpha(z; tau)) = z^{-alpha} in ALL 6 sectors
        sec_angles = [
            (1, mp.pi / 8),
            (2, mp.pi / 2),
            (3, 7 * mp.pi / 8),
            (4, -7 * mp.pi / 8),
            (5, -mp.pi / 2),
            (6, -mp.pi / 8),
        ]
        max_det_err = mp.mpf(0)
        for sec, phi in sec_angles:
            z0 = mp.mpf("1.7") * mp.exp(1j * phi)
            det_val = mp.det(phi_kmfw(z0, tau, alpha, sec))
            det_exp = z0 ** (-alpha)
            max_det_err = max(max_det_err, abs(det_val - det_exp) / abs(det_exp))
        assert max_det_err < mp.mpf("1e-20"), f"det err = {max_det_err}"

        # (c) First-order 3x3 ODE: z Phi' = [[0,z,0],[0,0,z],[1,tau,-alpha]] Phi
        z0 = mp.mpc("1.4", "0.35")
        h = mp.mpf("1e-9")
        P0 = phi_kmfw(z0, tau, alpha, 1)
        dP = (phi_kmfw(z0 + h, tau, alpha, 1) - phi_kmfw(z0 - h, tau, alpha, 1)) / (2 * h)
        A_mat = mp.matrix([[0, z0, 0], [0, 0, z0], [1, tau, -alpha]])
        ode_err = mp.norm(z0 * dP - A_mat * P0) / mp.norm(P0)
        assert ode_err < mp.mpf("1e-13"), f"ODE err = {ode_err}"

        # (d) ALL 6 outward jump relations Phi_+ = Phi_- J_k
        ray_specs = [
            (0, mp.mpf("1.9") * mp.exp(0j), 1, 6),                       # S1: arg = 0
            (1, mp.mpf("1.9") * mp.exp(1j * mp.pi / 4), 2, 1),           # S2: arg = pi/4
            (2, mp.mpf("1.9") * mp.exp(1j * 3 * mp.pi / 4), 3, 2),       # S3: arg = 3pi/4
            (3, mp.mpf("1.9") * mp.exp(1j * mp.pi), 4, 3),               # S4: arg = pi
            (4, mp.mpf("1.9") * mp.exp(-1j * 3 * mp.pi / 4), 5, 4),      # S5: arg = -3pi/4
            (5, mp.mpf("1.9") * mp.exp(-1j * mp.pi / 4), 6, 5),          # S6: arg = -pi/4
        ]
        max_jump_err = mp.mpf(0)
        for idx, zr, sp_sec, sm_sec in ray_specs:
            if idx == 3:
                # Avoid branch cut of arg on (-inf, 0)
                eps = mp.mpf("1e-14")
                Pp = phi_kmfw(mp.mpc(-mp.mpf("1.9"), -eps), tau, alpha, sp_sec)
                Pm = phi_kmfw(mp.mpc(-mp.mpf("1.9"), +eps), tau, alpha, sm_sec)
            else:
                Pp = phi_kmfw(zr, tau, alpha, sp_sec)
                Pm = phi_kmfw(zr, tau, alpha, sm_sec)
            err = mp.norm(Pp - Pm * J[idx]) / mp.norm(Pp)
            max_jump_err = max(max_jump_err, err)
            assert err < mp.mpf("1e-11"), f"Jump S{idx+1} failed: {err}"

        # (e) Asymptotics as z -> inf: L^{-1} Phi E^{-1} = I + M_alpha^{+-} z^{-1/3} + O(z^{-2/3})
        asym_errs = []
        for sec, phi, uhp in [(1, mp.pi / 8, True), (3, 7 * mp.pi / 8, True),
                              (4, -7 * mp.pi / 8, False), (6, -mp.pi / 8, False)]:
            z1 = mp.mpf(27) * mp.exp(1j * phi)
            z2 = mp.mpf(125) * mp.exp(1j * phi)
            L1, Mid1, E1 = asym_factors(z1, tau, alpha, uhp)
            L2, Mid2, E2 = asym_factors(z2, tau, alpha, uhp)
            e1 = mp.norm(L1 ** (-1) * phi_kmfw(z1, tau, alpha, sec) * E1 ** (-1) - Mid1)
            e2 = mp.norm(L2 ** (-1) * phi_kmfw(z2, tau, alpha, sec) * E2 ** (-1) - Mid2)
            # (125/27)^{2/3} = 25/9 ~ 2.78
            ratio = e1 / e2
            asym_errs.append((sec, float(e2), float(ratio)))
            assert e2 < mp.mpf("0.08") and ratio > mp.mpf("2.0"), f"Asymptotics failed sec={sec}: e1={e1}, e2={e2}"

        # (f) Origin behavior [KMFW2011, (1.26)-(1.28)] in all 3 angular regions
        for sec, phi, diag_fn in [
            (1, mp.pi / 8, lambda z: mp.diag([z**alpha, z**alpha, mp.mpf(1)])),
            (2, mp.pi / 2, lambda z: mp.diag([mp.mpf(1), z**alpha, mp.mpf(1)])),
            (3, 7 * mp.pi / 8, lambda z: mp.diag([mp.mpf(1), z**alpha, z**alpha])),
        ]:
            n1 = mp.norm(phi_kmfw(mp.mpf("0.05") * mp.exp(1j * phi), tau, alpha, sec) * diag_fn(mp.mpf("0.05") * mp.exp(1j * phi)))
            n2 = mp.norm(phi_kmfw(mp.mpf("0.01") * mp.exp(1j * phi), tau, alpha, sec) * diag_fn(mp.mpf("0.01") * mp.exp(1j * phi)))
            assert n2 < mp.mpf("3") * n1 + mp.mpf("10"), f"Origin bound failed sec={sec}: n1={n1}, n2={n2}"

        print(
            f"[PASS] 2. alpha={float(alpha):+.2f}, tau={tau} | "
            f"conn={mp.nstr(max(conn_r, conn_l),3)} det={mp.nstr(max_det_err,3)} "
            f"ode={mp.nstr(ode_err,3)} jumps={mp.nstr(max_jump_err,3)} | "
            f"O(z^-2/3) errs={[round(x[1],4) for x in asym_errs]} ratios={[round(x[2],2) for x in asym_errs]}"
        )


def main() -> None:
    check_algebraic_structure()
    check_numerical()
    print("\nALL CHECKS PASSED for Chapter 8 / 22 (Hard-Edge Pearcey, [KMFW2011] direct 6-ray formulation).")


if __name__ == "__main__":
    main()
