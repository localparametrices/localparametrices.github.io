#!/usr/bin/env python3
"""
High-precision verification script for Chapter 6 (folder 16-general-meijer-g):
General (r+1)x(r+1) Meijer-G Hard-Edge Parametrix (r >= 2), covering both:
  - General Ginibre-product parameter vector nu = (nu_0, nu_1, ..., nu_r)
    with Meijer-G parameters b = (nu_0, -nu_1, ..., -nu_r), and
  - Muttalib-Borodin specialization theta = 1/r: nu_0 = alpha > -1,
    nu_k = (k-1)/r for k = 1, ..., r.

Uses mpmath at mp.mp.dps = 50, verifying for r = 2 (3x3), r = 3 (4x4), and
r = 4 (5x5):
  1. Direct cross-check against mp.meijerg (g_0, g_q, and G_{0,q}^{q-1,0})
     plus exact Mellin-Barnes connection formulas on C*~.
  2. Exact outward jump relations Psi_+(z) = Psi_-(z) * J_k^out on Sigma_1,
     Sigma_2, Sigma_3 (< 1e-25) and unit determinant |det(Psi) - 1| < 1e-25.
  3. Local monodromy consistency around 0: M_0 = J_1^out * J_2^out * J_3^out
     with det(M_0) = 1, exact eigenvalues exp(-2*pi*i*(b_j - b_bar)), and
     Psi_1(e^{-2*pi*i}*z) = Psi_1(z) * M_0 (< 1e-25).
  4. Exact traceless first-order companion ODE z * Psi'(z) = A_can(z) * Psi(z)
     verified via high-order numerical differentiation in all 3 sectors (< 1e-25)
     and |Tr(A_can)| < 1e-40.
  5. Schwarz reflection symmetry for real parameter vectors (< 1e-25).
  6. Exact reduction at r = 2 matching the standalone 3x3 Meijer-G specialization
     of Chapter 6 (16-general-meijer-g):
     Psi_3x3(z; alpha) == diag(1, -1, -1) * Psi_gen(z; (alpha, 0, 1/2)) (< 1e-30),
     with identical J_1^out, J_2^out, J_3^out, M_0, M_1(alpha), M_2(alpha).
  7. Large-z asymptotics in all 3 sectors: verifies L_0 in SU(r+1),
     P_0^{-1} Psi_0 D^{-1} L_0^{-1} = I + K_1 z^{-1/q} + O(z^{-2/q}),
     canonical left-side Psi D^{-1} L_0^{-1} P_0^{-1} = I + M_1_mat z^{-1} + O(z^{-2}),
     and exact row-1 coefficients M_1(nu), ..., M_r(nu).
  8. Local z -> 0 column-wise Frobenius scaling via the upper-triangular
     column-mixing matrix R_2.
"""

import sys
import mpmath as mp

mp.mp.dps = 50

ZERO = mp.mpf(0)
ONE = mp.mpf(1)
TWO = mp.mpf(2)
HALF = mp.mpf(1) / 2
I = mp.j
PI = mp.pi

# Precompute polygamma(m-1, 1) / m! for m = 1..8
_PSI_ONE_DIV_FACT = [mp.mpc(0)] + [
    mp.psi(m - 1, ONE) / mp.factorial(m) for m in range(1, 9)
]


def mat_norm(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def mat_conj(M):
    return mp.matrix([[mp.conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


def cpow(rad, th, p):
    return mp.power(rad, p) * mp.exp(I * th * p)


def _is_close_int(x, tol=mp.mpf("1e-24")):
    return abs(x - mp.nint(x)) < tol


def elementary_sym_polys(vals):
    """Return [e_0, e_1, ..., e_n] for a list of n values."""
    n = len(vals)
    e = [mp.mpc(0)] * (n + 1)
    e[0] = mp.mpc(1)
    for v in vals:
        for k in range(n, 0, -1):
            e[k] += v * e[k - 1]
    return e


def poly_mul_trunc(a, b, deg):
    out = [mp.mpc(0)] * deg
    for i in range(min(len(a), deg)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), deg - i)):
            out[i + j] += ai * b[j]
    return out


def poly_exp_trunc(c, deg):
    out = [mp.mpc(0)] * deg
    out[0] = mp.exp(c[0])
    for n in range(1, deg):
        s = mp.mpc(0)
        for k in range(1, n + 1):
            s += k * c[k] * out[n - k]
        out[n] = s / n
    return out


def gamma_laurent_regular_part(x, deg):
    """
    For x near a non-positive integer -n (n >= 0), return the power series of
    eps * Gamma(-n + eps) truncated to length deg.
    Otherwise return the Taylor series of Gamma(x + eps) truncated to length deg.
    """
    if _is_close_int(x) and mp.re(x) < mp.mpf("0.5"):
        n = int(mp.nint(-mp.re(x)))
        pref = ((-ONE) ** n) / mp.factorial(n)
        if deg == 1:
            return [mp.mpc(pref)]
        log_c = [mp.mpc(0)] * deg
        for m in range(1, deg):
            hm = sum(mp.power(mp.mpf(j), -m) for j in range(1, n + 1)) if n > 0 else ZERO
            log_c[m] = _PSI_ONE_DIV_FACT[m] + hm / m
        ser = poly_exp_trunc(log_c, deg)
        return [pref * v for v in ser]
    else:
        g0 = mp.gamma(x)
        if deg == 1:
            return [mp.mpc(g0)]
        log_c = [mp.mpc(0)] * deg
        for m in range(1, deg):
            log_c[m] = mp.psi(m - 1, x) / mp.factorial(m)
        ser = poly_exp_trunc(log_c, deg)
        return [g0 * v for v in ser]


def g0_series_derivs(rad, phi, bs, num_derivs, max_k=220):
    """Return [theta^d g_0(rad*e^{i*phi}) for d in range(num_derivs)] in a single pass."""
    tol = mp.mpf("1e-44")
    b0 = bs[0]
    b_rest = bs[1:]
    pref = cpow(rad, phi, b0)
    z = rad * mp.exp(I * phi)
    totals = [mp.mpc(0)] * num_derivs
    max_seen = ZERO
    z_pow = mp.mpc(1)
    fact_k = ONE
    gammas = [mp.gamma(ONE - bj + b0) for bj in b_rest]
    for k in range(max_k):
        beta = b0 + k
        denom = fact_k
        for g in gammas:
            denom *= g
        base = ((-ONE) ** k) * z_pow / denom
        bp = ONE
        for d in range(num_derivs):
            totals[d] += base * bp
            bp *= beta
        at = abs(base)
        if at > max_seen:
            max_seen = at
        if k >= 15 and max_seen > 0 and at < tol * max_seen:
            break
        z_pow *= z
        fact_k *= (k + 1)
        for idx, bj in enumerate(b_rest):
            gammas[idx] *= (ONE - bj + beta)
    return [pref * t for t in totals]


def gq_sheet_derivs(rad, phi, bs, num_derivs, max_k=220):
    """
    Return [theta^d G_{0,q}^{q,0}(b_0, ..., b_r | rad*e^{i*phi}) for d in range(num_derivs)]
    on the universal cover C*~ in a single pass, supporting arbitrary pole multiplicities.
    """
    tol = mp.mpf("1e-44")
    log_z = mp.log(rad) + I * phi

    # Partition bs into residue classes modulo Z
    classes = []
    for b in bs:
        placed = False
        for cl in classes:
            if _is_close_int(b - cl[0]):
                cl.append(b)
                placed = True
                break
        if not placed:
            classes.append([b])
    class_bmins = [min(cl) for cl in classes]

    totals = [mp.mpc(0)] * num_derivs
    max_seen = ZERO
    for k in range(max_k):
        at = ZERO
        for b_min in class_bmins:
            s0 = -(b_min + k)
            p = 0
            for bj in bs:
                x = bj + s0
                if _is_close_int(x) and mp.re(x) < mp.mpf("0.5"):
                    p += 1
            if p == 0:
                continue
            z_m_s0 = cpow(rad, phi, -s0)
            if p == 1:
                # Fast path for simple pole
                coeff = mp.mpc(1)
                for bj in bs:
                    x = bj + s0
                    if _is_close_int(x) and mp.re(x) < mp.mpf("0.5"):
                        n = int(mp.nint(-mp.re(x)))
                        coeff *= ((-ONE) ** n) / mp.factorial(n)
                    else:
                        coeff *= mp.gamma(x)
                base = coeff * z_m_s0
                beta = -s0
                bp = ONE
                for d in range(num_derivs):
                    totals[d] += base * bp
                    bp *= beta
                at = max(at, abs(base))
            else:
                ser = [mp.mpc(0)] * p
                ser[0] = mp.mpc(1)
                for bj in bs:
                    ser = poly_mul_trunc(ser, gamma_laurent_regular_part(bj + s0, p), p)
                exp_ser = [((-log_z) ** m) / mp.factorial(m) for m in range(p)]
                ser = poly_mul_trunc(ser, exp_ser, p)
                lin = [mp.mpc(-s0), mp.mpc(-ONE)] + [mp.mpc(0)] * max(0, p - 2)
                cur = ser
                for d in range(num_derivs):
                    res = cur[p - 1] * z_m_s0
                    totals[d] += res
                    if d == 0:
                        at = max(at, abs(res))
                    if d + 1 < num_derivs:
                        cur = poly_mul_trunc(cur, lin, p)
        if at > max_seen:
            max_seen = at
        if k >= 18 and max_seen > 0 and at < tol * max_seen:
            break
    return totals


def nu_to_b(nu):
    return [mp.mpf(nu[0])] + [-mp.mpf(v) for v in nu[1:]]


def mb_nu(alpha, r):
    return [mp.mpf(alpha)] + [mp.mpf(k) / r for k in range(r)]


def compute_M_coeffs(bs, max_m):
    """Compute exact asymptotic coefficients M_0, ..., M_{max_m} of g_q(w) from the ODE."""
    q = len(bs)
    r = q - 1
    S_b = sum(bs)
    gamma = (S_b - mp.mpf(r) / 2) / q

    L_poly = []
    for n in range(max_m + 1):
        poly = {-n: mp.mpc(1)}
        for bj in bs:
            new_poly = {}
            for p, c in poly.items():
                new_poly[p + 1] = new_poly.get(p + 1, mp.mpc(0)) - c
                sc = gamma + mp.mpf(p) / q - bj
                new_poly[p] = new_poly.get(p, mp.mpc(0)) + sc * c
            poly = new_poly
        poly[q - n] = poly.get(q - n, mp.mpc(0)) - ((-ONE) ** q)
        assert abs(poly[q - n]) < mp.mpf("1e-40")
        L_poly.append(poly)

    M = [mp.mpc(0)] * (max_m + 1)
    M[0] = mp.mpc(1)
    for m in range(1, max_m + 1):
        target_pow = q - 1 - m
        rhs = mp.mpc(0)
        for n in range(m):
            rhs += L_poly[n].get(target_pow, mp.mpc(0)) * M[n]
        diag = L_poly[m][target_pow]
        assert abs(diag - ((-ONE) ** q) * m) < mp.mpf("1e-40")
        M[m] = -rhs / diag

    b_bar = S_b / q
    M1_closed = HALF * sum((bj - b_bar) ** 2 for bj in bs) - mp.mpf(q * q - 1) / (24 * q)
    assert abs(M[1] - M1_closed) < mp.mpf("1e-40")
    return M


def build_model_data(nu):
    bs = nu_to_b(nu)
    q = len(bs)
    r = q - 1
    b0 = bs[0]
    b_rest = bs[1:]
    B_r = sum(b_rest)
    S_b = sum(bs)
    b_bar = S_b / q
    gamma = (S_b - mp.mpf(r) / 2) / q
    sigma = -b_bar

    xis = [mp.exp(I * PI * (2 * k - r) / q) for k in range(q)]

    L0 = mp.matrix(q, q)
    for j in range(q):
        for k in range(q):
            L0[j, k] = ((-I * xis[k]) ** j) / mp.sqrt(q)
    L0_inv = mat_conj(L0.T)

    exp_neg = [mp.exp(-2 * I * PI * bj) for bj in b_rest]
    ek = elementary_sym_polys(exp_neg)
    ck = [
        ((-ONE) ** k) * mp.exp(I * PI * B_r) * ek[k] * mp.exp(I * PI * (2 * k - r) * gamma)
        for k in range(q)
    ]

    J1 = mp.eye(q)
    for k in range(r):
        J1[k, r] = ck[k] / ck[r]

    phase_j2 = mp.exp(I * PI * r / q)
    J2 = mp.matrix(q, q)
    J2[r, 0] = phase_j2
    for j in range(r):
        J2[j, j + 1] = phase_j2

    J3 = mp.eye(q)
    for k in range(1, q):
        J3[k, 0] = -ck[k] / ck[0]

    M = compute_M_coeffs(bs, max_m=2 * q)
    Q = [[mp.mpc(0)] * (2 * q + 1) for _ in range(q)]
    for m in range(2 * q + 1):
        Q[0][m] = M[m]
    for j in range(r):
        Q[j + 1][0] = mp.mpc(1)
        for m in range(1, 2 * q + 1):
            Q[j + 1][m] = Q[j][m] - (gamma + mp.mpf(j - (m - 1)) / q) * Q[j][m - 1]

    C0 = mp.eye(q)
    for j in range(q):
        for l in range(j):
            C0[j, l] = ((-I) ** (j - l)) * Q[j][j - l]
    C0_inv = C0 ** (-1)

    K1 = mp.matrix(q, q)
    for j in range(q):
        l = (j - 1) % q
        ell = (l - (j - 1)) // q
        K1[j, l] = ((-I) ** (j - l)) * (((-ONE) ** r) ** ell) * Q[j][1]

    S_diag = mp.diag([(-ONE) ** j for j in range(q)])
    S_perm = mp.matrix(q, q)
    for k in range(q):
        S_perm[k, r - k] = ONE

    e_b = elementary_sym_polys(bs)

    return {
        "nu": nu,
        "bs": bs,
        "q": q,
        "r": r,
        "b0": b0,
        "b_rest": b_rest,
        "B_r": B_r,
        "S_b": S_b,
        "b_bar": b_bar,
        "gamma": gamma,
        "sigma": sigma,
        "xis": xis,
        "L0": L0,
        "L0_inv": L0_inv,
        "ck": ck,
        "J1": J1,
        "J2": J2,
        "J3": J3,
        "M": M,
        "Q": Q,
        "C0": C0,
        "C0_inv": C0_inv,
        "K1": K1,
        "S_diag": S_diag,
        "S_perm": S_perm,
        "e_b": e_b,
    }


def P0_mat(rad, th, data):
    q, r = data["q"], data["r"]
    return mp.diag([cpow(rad, th, mp.mpf(2 * j - r) / (2 * q)) for j in range(q)])


def D_mat(rad, th, data):
    q, xis = data["q"], data["xis"]
    z1q = cpow(rad, th, ONE / q)
    return mp.diag([mp.exp(-q * xi * z1q) for xi in xis])


def A_unshifted_theta(rad, th, data):
    q, r = data["q"], data["r"]
    sigma, e_b = data["sigma"], data["e_b"]
    z = rad * mp.exp(I * th)
    A = mp.matrix(q, q)
    for j in range(r):
        A[j, j] = sigma
        A[j, j + 1] = -I
    A[r, r] = sigma
    A[r, 0] += -(I ** r) * z
    for m in range(q):
        A[r, m] += -(I ** r) * ((-ONE) ** (q - m)) * e_b[q - m] * ((-I) ** m)
    return A


def psi0_sector(rad, th, data, sector):
    """Evaluate unshifted Psi_0(rad * e^{i*th}; nu) in sector 1, 2, or 3."""
    q, r = data["q"], data["r"]
    bs, gamma, sigma, ck = data["bs"], data["gamma"], data["sigma"], data["ck"]
    pref = cpow(rad, th, sigma) / ((2 * PI) ** (mp.mpf(r) / 2))
    row_diag = mp.diag([I ** j for j in range(q)])
    c_s2 = ((2 * PI * I) ** r) / ck[r]
    c_s3 = ((2 * PI * I) ** r) / ck[0]

    cols = []
    if sector == 1:
        k_range = range(q)
        for k in k_range:
            ph = mp.exp(-I * PI * (2 * k - r) * gamma)
            vals = gq_sheet_derivs(rad, th + PI * (2 * k - r), bs, q)
            cols.append([ph * v for v in vals])
    elif sector == 2:
        for k in range(r):
            ph = mp.exp(-I * PI * (2 * k - r) * gamma)
            vals = gq_sheet_derivs(rad, th + PI * (2 * k - r), bs, q)
            cols.append([ph * v for v in vals])
        g0_vals = g0_series_derivs(rad, th, bs, q)
        cols.append([c_s2 * v for v in g0_vals])
    elif sector == 3:
        g0_vals = g0_series_derivs(rad, th, bs, q)
        cols.append([c_s3 * v for v in g0_vals])
        for k in range(1, q):
            ph = mp.exp(-I * PI * (2 * k - r) * gamma)
            vals = gq_sheet_derivs(rad, th + PI * (2 * k - r), bs, q)
            cols.append([ph * v for v in vals])
    else:
        raise ValueError(f"Invalid sector {sector}")

    W = mp.matrix(q, q)
    for d in range(q):
        for col in range(q):
            W[d, col] = cols[col][d]
    return pref * row_diag * W


def psi_sector(rad, th, data, sector):
    return data["C0_inv"] * psi0_sector(rad, th, data, sector)


def build_R2_matrix(data, ordered_b_rest=None):
    q, r = data["q"], data["r"]
    gamma = data["gamma"]
    if ordered_b_rest is None:
        ordered_b_rest = sorted(data["b_rest"], reverse=True)
    R2 = mp.eye(q)
    for m in range(1, r):
        tail = ordered_b_rest[r - m :]
        B_tail = sum(tail)
        e_tail = elementary_sym_polys([mp.exp(-2 * I * PI * bj) for bj in tail])
        raw = [
            ((-ONE) ** l) * mp.exp(I * PI * B_tail) * e_tail[l] * mp.exp(I * PI * (2 * l - r) * gamma)
            for l in range(m + 1)
        ]
        for l in range(m + 1):
            R2[l, m] = raw[l] / raw[m]
    return R2


def radial_deriv_matrix(rad0, th, data, sector):
    """
    Compute rad0 * d/drad Psi(rad0 * e^{i*th}) via an 8th-order central
    finite-difference stencil (only 8 matrix evaluations, > 35-digit accuracy
    at dps = 50 with h = 1e-5).
    """
    h = mp.mpf("1e-5")
    # 8th-order central difference weights for f'(x):
    # (1/h) * sum_{k=1}^4 w_k * (f(x + k*h) - f(x - k*h))
    weights = [
        (1, mp.mpf(4) / 5),
        (2, -mp.mpf(1) / 5),
        (3, mp.mpf(4) / 105),
        (4, -mp.mpf(1) / 280),
    ]
    q = data["q"]
    acc = mp.matrix(q, q)
    for k, w in weights:
        fp = psi_sector(rad0 + k * h, th, data, sector)
        fm = psi_sector(rad0 - k * h, th, data, sector)
        acc += w * (fp - fm)
    return (rad0 / h) * acc


def verify_case(label, nu, check_asymp=True, check_zero=True):
    data = build_model_data(nu)
    q, r, bs = data["q"], data["r"], data["bs"]
    L0, L0_inv = data["L0"], data["L0_inv"]
    J1, J2, J3 = data["J1"], data["J2"], data["J3"]
    C0, C0_inv = data["C0"], data["C0_inv"]

    # 0. Algebraic identities: L0 in SU(q), det J_k = 1, gluing jump identity
    assert mat_norm(L0 * L0_inv - mp.eye(q)) < mp.mpf("1e-42")
    assert abs(mp.det(L0) - ONE) < mp.mpf("1e-42")
    assert abs(mp.det(J1) - ONE) < mp.mpf("1e-42")
    assert abs(mp.det(J2) - ONE) < mp.mpf("1e-42")
    assert abs(mp.det(J3) - ONE) < mp.mpf("1e-42")
    omega_diag = mp.exp(I * PI * r / q) * mp.diag([mp.exp(-2 * I * PI * j / q) for j in range(q)])
    assert mat_norm(L0_inv * omega_diag * L0 - J2) < mp.mpf("1e-42")

    # 1. Cross-check g_0, g_q, and G_{0,q}^{q-1,0} against mp.meijerg + MB connection
    is_generic = True
    for i in range(q):
        for j in range(i + 1, q):
            if _is_close_int(bs[i] - bs[j]):
                is_generic = False

    max_mg = ZERO
    for rad in [mp.mpf("0.6"), mp.mpf("1.7")]:
        z_test = rad * mp.exp(I * mp.mpf("0.45"))
        ref_g0 = mp.meijerg([[], []], [[bs[0]], bs[1:]], z_test)
        err_g0 = abs(g0_series_derivs(rad, mp.mpf("0.45"), bs, 1)[0] - ref_g0)
        max_mg = max(max_mg, err_g0)
        assert err_g0 < mp.mpf("1e-30"), f"{label}: g0 vs meijerg fail: {err_g0}"

        if is_generic:
            ref_gq = mp.meijerg([[], []], [bs, []], z_test)
            err_gq = abs(gq_sheet_derivs(rad, mp.mpf("0.45"), bs, 1)[0] - ref_gq)
            max_mg = max(max_mg, err_gq)
            assert err_gq < mp.mpf("1e-30"), f"{label}: gq vs meijerg fail: {err_gq}"

            th_c = mp.mpf("2.2")
            w_c = rad * mp.exp(I * (th_c - PI))
            ref_gqm1 = mp.meijerg([[], []], [bs[:-1], [bs[-1]]], w_c)
            lhs_conn = (2 * PI * I) * ref_gqm1
            rhs_conn = (
                mp.exp(I * PI * bs[-1]) * gq_sheet_derivs(rad, th_c - 2 * PI, bs, 1)[0]
                - mp.exp(-I * PI * bs[-1]) * gq_sheet_derivs(rad, th_c, bs, 1)[0]
            )
            err_conn = abs(lhs_conn - rhs_conn)
            max_mg = max(max_mg, err_conn)
            assert err_conn < mp.mpf("1e-30"), f"{label}: G^{{q-1,0}} conn fail: {err_conn}"

        for th in [mp.mpf("0.4"), mp.mpf("2.4")]:
            lhs = ((2 * PI * I) ** r) * g0_series_derivs(rad, th, bs, 1)[0]
            rhs = sum(
                data["ck"][k]
                * mp.exp(-I * PI * (2 * k - r) * data["gamma"])
                * gq_sheet_derivs(rad, th + PI * (2 * k - r), bs, 1)[0]
                for k in range(q)
            )
            err_mb = abs(lhs - rhs)
            max_mg = max(max_mg, err_mb)
            assert err_mb < mp.mpf("1e-30"), f"{label}: MB conn fail: {err_mb}"

    # 2. Jump conditions on Sigma_1, Sigma_2, Sigma_3 + det == 1
    th1, th3 = 2 * PI / 3, -2 * PI / 3
    max_j = ZERO
    max_det = ZERO
    for rad in [mp.mpf("0.6"), mp.mpf("1.5")]:
        e1 = mat_norm(psi_sector(rad, th1, data, 2) - psi_sector(rad, th1, data, 1) * J1)
        e2 = mat_norm(psi_sector(rad, -PI, data, 3) - psi_sector(rad, PI, data, 2) * J2)
        e3 = mat_norm(psi_sector(rad, th3, data, 1) - psi_sector(rad, th3, data, 3) * J3)
        max_j = max(max_j, e1, e2, e3)
        assert max(e1, e2, e3) < mp.mpf("1e-25"), f"{label}: jump fail {e1}, {e2}, {e3}"

        for s, th in [(1, mp.mpf("0.4")), (2, mp.mpf("2.5")), (3, mp.mpf("-2.5"))]:
            ed = abs(mp.det(psi_sector(rad, th, data, s)) - ONE)
            max_det = max(max_det, ed)
            assert ed < mp.mpf("1e-25"), f"{label}: det fail s={s}: {ed}"

    # 3. Local monodromy M_0 = J1 * J2 * J3
    M0 = J1 * J2 * J3
    assert abs(mp.det(M0) - ONE) < mp.mpf("1e-40")
    for bj in bs:
        lam = mp.exp(-2 * I * PI * (bj - data["b_bar"]))
        assert abs(mp.det(lam * mp.eye(q) - M0)) < mp.mpf("1e-35"), f"{label}: M0 eig fail"
    rad_m, th_m = mp.mpf("1.2"), mp.mpf("0.35")
    e_mono = mat_norm(
        psi_sector(rad_m, th_m - 2 * PI, data, 1) - psi_sector(rad_m, th_m, data, 1) * M0
    )
    assert e_mono < mp.mpf("1e-25"), f"{label}: monodromy fail: {e_mono}"

    # 4. Exact traceless first-order companion ODE: z * Psi'(z) = A_can(z) * Psi(z)
    max_ode = ZERO
    rad0 = mp.mpf("1.3")
    for s, th in [(1, mp.mpf("0.45")), (2, mp.mpf("2.45")), (3, mp.mpf("-2.45"))]:
        A_can = C0_inv * A_unshifted_theta(rad0, th, data) * C0
        assert abs(sum(A_can[i, i] for i in range(q))) < mp.mpf("1e-40")
        Psi_val = psi_sector(rad0, th, data, s)
        z_Psi_prime = radial_deriv_matrix(rad0, th, data, s)
        e_ode = mat_norm(z_Psi_prime - A_can * Psi_val)
        max_ode = max(max_ode, e_ode)
        assert e_ode < mp.mpf("1e-25"), f"{label}: ODE fail s={s}: {e_ode}"

    # 5. Schwarz reflection symmetry
    max_sw = ZERO
    for s, s_bar, th in [(1, 1, mp.mpf("0.45")), (2, 3, mp.mpf("2.45"))]:
        lhs = mat_conj(psi_sector(rad0, -th, data, s_bar))
        rhs = data["S_diag"] * psi_sector(rad0, th, data, s) * data["S_perm"]
        e_sw = mat_norm(lhs - rhs)
        max_sw = max(max_sw, e_sw)
        assert e_sw < mp.mpf("1e-25"), f"{label}: Schwarz fail: {e_sw}"

    # 6. Large-z asymptotics in all 3 sectors
    asymp_str = "skipped"
    if check_asymp:
        if q == 3:
            rs = [mp.mpf(40), mp.mpf(120)]
        elif q == 4:
            rs = [mp.mpf(150), mp.mpf(450)]
        else:
            rs = [mp.mpf(800), mp.mpf(2400)]
        test_pts = [
            (1, mp.mpf("0.4")),
            (2, mp.mpf("2.5")),
            (3, mp.mpf("-2.5")),
        ]
        errs_R0_0, errs_R0_1, errs_R_0, errs_row1 = [], [], [], []
        for rad in rs:
            e0 = e1 = eR = er1 = ZERO
            for s, th in test_pts:
                z = rad * mp.exp(I * th)
                z1q = cpow(rad, th, ONE / q)
                P0 = P0_mat(rad, th, data)
                P0_inv = mp.diag([ONE / P0[j, j] for j in range(q)])
                D = D_mat(rad, th, data)
                D_inv = mp.diag([ONE / D[j, j] for j in range(q)])
                psi0 = psi0_sector(rad, th, data, s)
                psi = C0_inv * psi0
                R0 = P0_inv * psi0 * D_inv * L0_inv
                R = psi * D_inv * L0_inv * P0_inv
                e0 = max(e0, mat_norm(R0 - mp.eye(q)))
                e1 = max(e1, mat_norm(R0 - (mp.eye(q) + data["K1"] / z1q)))
                eR = max(eR, mat_norm(R - mp.eye(q)))
                for l in range(1, q):
                    m1_0l = ((-ONE) ** r) * (I ** l) * data["M"][q - l]
                    er1 = max(er1, abs(R[0, l] - m1_0l / z))
            errs_R0_0.append(e0)
            errs_R0_1.append(e1)
            errs_R_0.append(eR)
            errs_row1.append(er1)

        rat_R0 = errs_R0_0[0] / errs_R0_0[1]
        rat_R = errs_R_0[0] / errs_R_0[1]
        rat_row1 = errs_row1[0] / errs_row1[1]
        assert rat_R0 > mp.power(3, ONE / q) * mp.mpf("0.85"), f"{label}: R0 ratio fail: {rat_R0}"
        assert errs_R0_1[1] < errs_R0_0[1], f"{label}: K1 did not improve R0"
        assert rat_R > mp.mpf("2.2"), f"{label}: left R ratio fail: {rat_R}, errs={errs_R_0}"
        assert rat_row1 > mp.mpf("5.0"), f"{label}: row1 O(z^-2) ratio fail: {rat_row1}, errs={errs_row1}"
        asymp_str = f"R={float(errs_R_0[1]):.2e} rat1={float(rat_R):.2f} rat2={float(rat_row1):.2f}"

    # 7. Local z -> 0 column-wise Frobenius scaling via R_2
    zero_str = "skipped"
    if check_zero and is_generic:
        ordered_b_rest = sorted(data["b_rest"], reverse=True)
        R2 = build_R2_matrix(data, ordered_b_rest)
        assert abs(mp.det(R2) - ONE) < mp.mpf("1e-42")
        col_exps = [
            data["sigma"] + min([bs[0]] + ordered_b_rest[: r - m]) for m in range(r)
        ] + [data["sigma"] + bs[0]]
        th_z = mp.mpf("2.5")
        norms_z = []
        for rad_z in [mp.mpf("1e-5"), mp.mpf("1e-7")]:
            M_loc = psi_sector(rad_z, th_z, data, 2) * R2
            scale = mp.diag([cpow(rad_z, th_z, -p) for p in col_exps])
            norms_z.append(mat_norm(M_loc * scale))
        assert norms_z[1] < mp.mpf("1.5") * norms_z[0] + mp.mpf("1e-10"), f"{label}: zero bound fail {norms_z}"
        zero_str = f"z0_norm={float(norms_z[1]):.2e}"

    print(
        f"{label:<32s} | mg={float(max_mg):.1e} jump={float(max_j):.1e} "
        f"det={float(max_det):.1e} mono={float(e_mono):.1e} "
        f"ode={float(max_ode):.1e} sw={float(max_sw):.1e} | {asymp_str} | {zero_str}"
    )


def _r2_g0_series(r, phi, alpha, deriv=0, max_k=160):
    """Exact convergent series for theta^deriv g_0(r * exp(i*phi)) at r = 2 (theta = 1/2)."""
    tol = mp.mpf("1e-44")
    total = mp.mpc(0)
    max_seen = ZERO
    pref = cpow(r, phi, alpha)
    z = r * mp.exp(I * phi)
    for k in range(max_k):
        beta = alpha + k
        bpow = ONE if deriv == 0 else (beta ** deriv)
        term = (
            ((-ONE) ** k)
            * bpow
            * (z ** k)
            / (mp.factorial(k) * mp.gamma(1 + beta) * mp.gamma(mp.mpf(3) / 2 + beta))
        )
        total += term
        at = abs(term)
        if at > max_seen:
            max_seen = at
        if k >= 12 and max_seen > 0 and at < tol * max_seen:
            break
    return pref * total


def _r2_double_pole_term(r, phi, beta, c, A, log_z, deriv):
    z_pow = cpow(r, phi, beta)
    if deriv == 0:
        return c * z_pow * (A - log_z)
    if deriv == 1:
        return c * z_pow * (beta * (A - log_z) - ONE)
    if deriv == 2:
        return c * z_pow * (beta * beta * (A - log_z) - TWO * beta)
    raise ValueError(f"Unsupported deriv={deriv}")


def _r2_g3_sheet(r, phi, alpha, deriv=0, max_k=160):
    """Exact residue series for theta^deriv G_{0,3}^{3,0}(alpha, -1/2, 0 | r * exp(i*phi))."""
    tol = mp.mpf("1e-44")
    log_z = mp.log(r) + I * phi
    total = mp.mpc(0)
    max_seen = ZERO

    if _is_close_int(alpha):
        n = int(mp.nint(alpha))
        if n == 0:
            for k in range(max_k):
                beta = mp.mpf(k)
                A = TWO * mp.digamma(k + 1) + mp.digamma(-k - HALF)
                c = mp.gamma(-k - HALF) / (mp.factorial(k) ** 2)
                t1 = _r2_double_pole_term(r, phi, beta, c, A, log_z, deriv)
                beta2 = k - HALF
                b2pow = ONE if deriv == 0 else (beta2 ** deriv)
                c2 = ((-ONE) ** k) / mp.factorial(k) * (mp.gamma(HALF - k) ** 2)
                t2 = c2 * b2pow * cpow(r, phi, beta2)
                total += t1 + t2
                at = max(abs(t1), abs(t2))
                if at > max_seen:
                    max_seen = at
                if k >= 12 and max_seen > 0 and at < tol * max_seen:
                    break
            return total
        if n == 1:
            total += mp.gamma(-HALF) * (ONE if deriv == 0 else ZERO)
            for k in range(max_k):
                beta2 = k - HALF
                b2pow = ONE if deriv == 0 else (beta2 ** deriv)
                c2 = (
                    ((-ONE) ** k)
                    / mp.factorial(k)
                    * mp.gamma(mp.mpf(3) / 2 - k)
                    * mp.gamma(HALF - k)
                )
                t2 = c2 * b2pow * cpow(r, phi, beta2)
                beta = mp.mpf(k + 1)
                A = mp.digamma(k + 1) + mp.digamma(k + 2) + mp.digamma(-k - mp.mpf(3) / 2)
                c = -mp.gamma(-k - mp.mpf(3) / 2) / (mp.factorial(k) * mp.factorial(k + 1))
                t1 = _r2_double_pole_term(r, phi, beta, c, A, log_z, deriv)
                total += t1 + t2
                at = max(abs(t1), abs(t2))
                if at > max_seen:
                    max_seen = at
                if k >= 12 and max_seen > 0 and at < tol * max_seen:
                    break
            return total
        raise NotImplementedError(f"Integer alpha={alpha} not implemented")

    bs = [alpha, -HALF, ZERO]
    for k in range(max_k):
        kterm = mp.mpc(0)
        at = ZERO
        for j in range(3):
            beta = bs[j] + k
            bpow = ONE if deriv == 0 else (beta ** deriv)
            prod_g = ONE
            for l in range(3):
                if l != j:
                    prod_g *= mp.gamma(bs[l] - bs[j] - k)
            term = ((-ONE) ** k) / mp.factorial(k) * prod_g * bpow * cpow(r, phi, beta)
            kterm += term
            at = max(at, abs(term))
        total += kterm
        if at > max_seen:
            max_seen = at
        if k >= 12 and max_seen > 0 and at < tol * max_seen:
            break
    return total


def _r2_constants_for_alpha(alpha):
    third = ONE / 3
    gamma = alpha / 3 - HALF
    M1 = (12 * alpha * alpha + 6 * alpha - 1) / 36
    M2 = HALF * M1 * (M1 - TWO / 3) - (alpha * gamma / 2) * (HALF + TWO * gamma / 3)
    b = M1 - gamma
    c = M1 - 2 * gamma - third
    z0 = M2 + (third - 2 * gamma) * M1 + gamma * gamma
    C0 = mp.matrix([[ONE, ZERO, ZERO], [I * b, ONE, ZERO], [z0, -I * c, ONE]])
    C0_inv = mp.matrix([[ONE, ZERO, ZERO], [-I * b, ONE, ZERO], [b * c - z0, I * c, ONE]])
    return {"M1": M1, "M2": M2, "C0": C0, "C0_inv": C0_inv}


def _r2_jump_matrices(alpha):
    omega = mp.exp(2 * I * PI / 3)
    p = mp.exp(-4 * I * PI * alpha / 3)
    pinv = mp.exp(4 * I * PI * alpha / 3)
    J1 = mp.matrix([[ONE, ZERO, -p], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]])
    J2 = omega * mp.matrix([[ZERO, ONE, ZERO], [ZERO, ZERO, ONE], [ONE, ZERO, ZERO]])
    J3 = mp.matrix([[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [pinv, ZERO, ONE]])
    return J1, J2, J3


def _r2_psi_sector(r, th, alpha, sector, C0_inv):
    em = -mp.exp(2 * I * PI * alpha / 3)
    ep = -mp.exp(-2 * I * PI * alpha / 3)
    c_s2 = -4 * PI * PI * I * mp.exp(-2 * I * PI * alpha / 3)
    c_s3 = 4 * PI * PI * I * mp.exp(2 * I * PI * alpha / 3)
    pref = (ONE / (2 * PI)) * cpow(r, th, mp.mpf(1) / 6 - alpha / 3)
    row_diag = mp.diag([ONE, -I, ONE])
    W = mp.matrix(3, 3)
    for d in range(3):
        u0 = _r2_g3_sheet(r, th, alpha, d)
        um = em * _r2_g3_sheet(r, th - 2 * PI, alpha, d)
        up = ep * _r2_g3_sheet(r, th + 2 * PI, alpha, d)
        g0 = _r2_g0_series(r, th, alpha, d)
        if sector == 1:
            row = [um, u0, up]
        elif sector == 2:
            row = [um, u0, c_s2 * g0]
        elif sector == 3:
            row = [c_s3 * g0, u0, up]
        else:
            raise ValueError(f"Invalid sector {sector}")
        for col in range(3):
            W[d, col] = row[col]
    return C0_inv * pref * row_diag * W


def verify_reduction_to_3x3_specialization():
    omega = mp.exp(2 * I * PI / 3)
    omega2 = mp.exp(-2 * I * PI / 3)
    L0_r2 = (ONE / mp.sqrt(3)) * mp.matrix(
        [[ONE, ONE, ONE], [I * omega2, I, I * omega], [omega, ONE, omega2]]
    )
    D_sgn = mp.diag([ONE, -ONE, -ONE])
    max_diff = ZERO
    for alpha in [mp.mpf("0.37"), mp.mpf("-0.31"), mp.mpf("0"), mp.mpf("1")]:
        nu = mb_nu(alpha, 2)
        data = build_model_data(nu)
        consts_r2 = _r2_constants_for_alpha(alpha)
        J1_r2, J2_r2, J3_r2 = _r2_jump_matrices(alpha)

        assert mat_norm(data["J1"] - J1_r2) < mp.mpf("1e-42")
        assert mat_norm(data["J2"] - J2_r2) < mp.mpf("1e-42")
        assert mat_norm(data["J3"] - J3_r2) < mp.mpf("1e-42")
        assert abs(data["M"][1] - consts_r2["M1"]) < mp.mpf("1e-42")
        assert abs(data["M"][2] - consts_r2["M2"]) < mp.mpf("1e-42")
        assert mat_norm(D_sgn * data["L0"] - L0_r2) < mp.mpf("1e-42")
        assert mat_norm(D_sgn * data["C0"] * D_sgn - consts_r2["C0"]) < mp.mpf("1e-42")

        rad = mp.mpf("1.3")
        for s, th in [(1, mp.mpf("0.45")), (2, mp.mpf("2.45")), (3, mp.mpf("-2.45"))]:
            psi_gen = psi_sector(rad, th, data, s)
            psi_r2 = _r2_psi_sector(rad, th, alpha, s, consts_r2["C0_inv"])
            err = mat_norm(D_sgn * psi_gen - psi_r2)
            max_diff = max(max_diff, err)
            assert err < mp.mpf("1e-30"), f"r=2 reduction fail alpha={alpha}, s={s}: {err}"

    print(f"Exact r=2 reduction to Chapter 6 (16-general-meijer-g): max_diff = {float(max_diff):.1e} [PASS]")


def main():
    print("Chapter 6 (16-general-meijer-g): General (r+1)x(r+1) Meijer-G Parametrix Verification (mp.mp.dps = 50)")
    print("=" * 118)

    # r = 2 (3x3): Muttalib-Borodin + General Ginibre
    verify_case("r=2 MB alpha=0.37", mb_nu(mp.mpf("0.37"), 2))
    verify_case("r=2 MB alpha=0 (deg)", mb_nu(mp.mpf("0"), 2))
    verify_case("r=2 Ginibre nu=(0,0.2,0.7)", [mp.mpf("0"), mp.mpf("0.2"), mp.mpf("0.7")])
    verify_case("r=2 Ginibre nu=(0,0,1) deg", [mp.mpf("0"), mp.mpf("0"), mp.mpf("1")])

    # r = 3 (4x4): Muttalib-Borodin + General Ginibre
    verify_case("r=3 MB alpha=0.37", mb_nu(mp.mpf("0.37"), 3))
    verify_case("r=3 MB alpha=-0.25", mb_nu(mp.mpf("-0.25"), 3))
    verify_case("r=3 MB alpha=0 (deg)", mb_nu(mp.mpf("0"), 3))
    verify_case("r=3 Ginibre nu=(0,0.15,0.4,0.8)", [mp.mpf("0"), mp.mpf("0.15"), mp.mpf("0.4"), mp.mpf("0.8")])
    verify_case("r=3 Ginibre nu=(0,0,1,2) deg", [mp.mpf("0"), mp.mpf("0"), mp.mpf("1"), mp.mpf("2")])

    # r = 4 (5x5): Muttalib-Borodin + General Ginibre
    verify_case("r=4 MB alpha=0.37", mb_nu(mp.mpf("0.37"), 4))
    verify_case("r=4 MB alpha=0 (deg)", mb_nu(mp.mpf("0"), 4))
    verify_case("r=4 Ginibre nu=(0,0.1,0.3,0.6,0.9)", [mp.mpf("0"), mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.6"), mp.mpf("0.9")])
    verify_case("r=4 Ginibre nu=(0,0,1,1,2) deg", [mp.mpf("0"), mp.mpf("0"), mp.mpf("1"), mp.mpf("1"), mp.mpf("2")])

    print("-" * 118)
    verify_reduction_to_3x3_specialization()
    print("=" * 118)
    print("ALL CHECKS PASSED.")
    sys.exit(0)


if __name__ == "__main__":
    main()
