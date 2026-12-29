"""
Symbolic (SymPy) and high-precision numerical (mpmath, dps=45) verification
for Chapter 11: Painleve I Parametrix and its companion P_I^(2) model.

Checks performed:
  1. Canonical normalization matrix M identities (matching Ch. 1 and Ch. 7).
  2. Kapaev 6-ray cyclic Stokes product S0*S1*S2*J3*Sm2*Sm1 == I and exact
     equivalence with c_k = I*(1 + c_{k+2}*c_{k+3}) on Z/5Z, plus Schwarz symmetry.
  3. All 5 tritronquee reductions, the 1-parameter tronquee family, and the
     5-fold rotational symmetry transformation of Psi and Psi_1.
  4. Full P_I Lax pair (A, B) expansion from Psi_1, Psi_2, Psi_3, gauge
     transformation to (A_tilde, B_tilde), determinant identity fixing C_0 = 0
     and H_I, zero-curvature residual literally 0 for y'' = 6y^2 + s, and
     H_I'(s) = -y(s), plus the lambda = zeta^(1/2) Flaschka-Newell form.
  5. High-precision mpmath (dps=45) test of the tritronquee asymptotic series
     y_0(s) ~ -sqrt(-s/6) * sum gamma_k (-s)^(-5k/2) in y'' - 6y^2 - s and
     Hamiltonian identity H_I(s) = (y')^2/2 - 2y^3 - s*y (plus rotated y_1).
  6. Companion P_I^(2) model: decay signs at +/- 6pi/7 (vs +1/2 at +/- 2pi/3),
     branch cut consistency, Lax pair (A^(2), B^(2), C^(2)), determinant fixing
     all integration constants, fourth-order P_I^(2) ODE, KdV flow, and
     (A^(2), C^(2)) compatibility, plus mpmath (dps=45) asymptotic series check
     at t = 0 for s = +/- 200.
  7. Gluing prefactor E(z) jump cancellation and boundary matching exponents
     N^(-1/5) (for P_I) and N^(-1/7) (for P_I^(2)).
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 45

I = sp.I
pi = sp.pi
sqrt2 = sp.sqrt(2)

SIG1 = sp.Matrix([[0, 1], [1, 0]])
SIG2 = sp.Matrix([[0, -I], [I, 0]])
SIG3 = sp.Matrix([[1, 0], [0, -1]])
EYE = sp.eye(2)
ZERO = sp.zeros(2, 2)

M_MAT = (EYE + I * SIG1) / sqrt2
M_INV = (EYE - I * SIG1) / sqrt2
J3 = sp.Matrix([[0, -1], [1, 0]])


def mat_simplify(mat):
    return mat.applyfunc(lambda e: sp.simplify(sp.expand(e)))


def laurent_coeff(expr, var, power, max_neg=6):
    """Exact coefficient of var**power in a Laurent polynomial in var."""
    total = sp.Integer(0)
    for term in sp.Add.make_args(sp.expand(expr)):
        c, e = term.as_coeff_exponent(var)
        if e == power:
            total += c
    return total


def mat_laurent_coeff(mat, var, power, max_neg=6):
    return mat.applyfunc(lambda e: laurent_coeff(e, var, power, max_neg=max_neg))


def check_normalization():
    assert mat_simplify(M_MAT * M_INV - EYE) == ZERO
    assert sp.simplify(M_MAT.det() - 1) == 0
    assert mat_simplify(M_MAT * SIG3 * M_INV - SIG2) == ZERO
    assert mat_simplify(M_INV * (I * SIG3) * M_MAT - J3) == ZERO
    assert mat_simplify(M_MAT * J3 * M_INV - I * SIG3) == ZERO
    assert mat_simplify(SIG3 * sp.conjugate(M_MAT) * SIG3 - M_MAT) == ZERO
    print("[PASS] 1. Canonical normalization matrix M identities.")


def stokes_mats(s0, s1, s2, sm2, sm1):
    S0 = sp.Matrix([[1, s0], [0, 1]])
    S1 = sp.Matrix([[1, 0], [s1, 1]])
    S2 = sp.Matrix([[1, s2], [0, 1]])
    Sm2 = sp.Matrix([[1, sm2], [0, 1]])
    Sm1 = sp.Matrix([[1, 0], [sm1, 1]])
    return S0, S1, S2, J3, Sm2, Sm1


def check_kapaev_manifold():
    # Direct equivalence in s-variables
    s0, s1, s2, sm2, sm1 = sp.symbols("s0 s1 s2 sm2 sm1")
    S0, S1, S2, J3_, Sm2, Sm1 = stokes_mats(s0, s1, s2, sm2, sm1)
    lhs = S0 * S1 * S2 * J3_
    rhs = (Sm2 * Sm1).inv()
    diff = lhs - rhs
    assert sp.expand(diff[1, 1] - (-(s1 + 1 + sm2 * sm1))) == 0
    assert sp.expand(diff[0, 1] - (sm2 - 1 - s0 * s1)) == 0
    assert sp.expand(diff[1, 0] - (sm1 + 1 + s1 * s2)) == 0

    # Generic chart of Kapaev manifold c_k = I*(1 + c_{k+2}*c_{k+3})
    c0, c1 = sp.symbols("c0 c1")
    c3 = I * (1 + c0 * c1)
    c4 = (I - c1) / (1 + c0 * c1)
    c2 = I * (1 + c4 * c0)
    cs = [c0, c1, c2, c3, c4]
    for k in range(5):
        rel = sp.simplify(cs[k] - I * (1 + cs[(k + 2) % 5] * cs[(k + 3) % 5]))
        assert rel == 0, f"Kapaev relation failed at k={k}: {rel}"

    # Check exact cyclic matrix product == I under gauge scaling
    s_vals = (-I * c0, I * c1, -I * c2, -I * c3, I * c4)
    mats = stokes_mats(*s_vals)
    prod = mats[0] * mats[1] * mats[2] * mats[3] * mats[4] * mats[5]
    assert mat_simplify(prod - EYE) == ZERO

    # Check all 5 s-relations
    s0v, s1v, s2v, sm2v, sm1v = s_vals
    assert sp.simplify(sm2v - (1 + s0v * s1v)) == 0
    assert sp.simplify(sm1v + (1 + s1v * s2v)) == 0
    assert sp.simplify(s0v - (1 - s2v * sm2v)) == 0
    assert sp.simplify(s1v + (1 + sm2v * sm1v)) == 0
    assert sp.simplify(s2v - (1 + sm1v * s0v)) == 0

    # Check Schwarz symmetry conditions on jump matrices
    s0_r = sp.Symbol("s0_r", real=True)
    s1_c, s2_c = sp.symbols("s1_c s2_c")
    S0r, S1r, S2r, J3r, Sm2r, Sm1r = stokes_mats(
        s0_r, s1_c, s2_c, sp.conjugate(s2_c), sp.conjugate(s1_c)
    )
    assert mat_simplify(SIG3 * sp.conjugate(S0r).inv() * SIG3 - S0r) == ZERO
    assert mat_simplify(SIG3 * sp.conjugate(S1r).inv() * SIG3 - Sm1r) == ZERO
    assert mat_simplify(SIG3 * sp.conjugate(S2r).inv() * SIG3 - Sm2r) == ZERO
    assert mat_simplify(SIG3 * sp.conjugate(J3r).inv() * SIG3 - J3r) == ZERO
    # Verify E_0..E_5 sector removal matrices (Remark 11.2(iii)) on the cyclic manifold
    S0m, S1m, S2m, J3m, Sm2m, Sm1m = mats
    E_mats = [EYE, S1m, S1m * S2m, S1m * S2m * J3m, S1m * S2m * J3m * Sm2m, S1m * S2m * J3m * Sm2m * Sm1m]
    assert mat_simplify(E_mats[5] - S0m.inv()) == ZERO
    J_seq = [S0m, S1m, S2m, J3m, Sm2m, Sm1m]
    for k in range(1, 6):
        assert mat_simplify(E_mats[k - 1] * J_seq[k] * E_mats[k].inv() - EYE) == ZERO
    assert mat_simplify(E_mats[5] * S0m * E_mats[0].inv() - EYE) == ZERO
    print("[PASS] 2. Kapaev 6-ray cyclic Stokes product == I, E_0..E_5 removal, and Schwarz symmetry.")


def check_tritronquee_and_rotation():
    # 1-parameter tronquee family: c0 = 0
    c1 = sp.Symbol("c1")
    ct = [sp.Integer(0), c1, I, I, I - c1]
    for k in range(5):
        assert sp.simplify(ct[k] - I * (1 + ct[(k + 2) % 5] * ct[(k + 3) % 5])) == 0
    mt = stokes_mats(-I * ct[0], I * ct[1], -I * ct[2], -I * ct[3], I * ct[4])
    assert mat_simplify(mt[0] * mt[1] * mt[2] * mt[3] * mt[4] * mt[5] - EYE) == ZERO

    # All 5 tritronquee points
    tri_table = [
        ((I, I, 0, 0, I), (1, -1, 0, 0, -1)),
        ((I, 0, 0, I, I), (1, 0, 0, 1, -1)),
        ((0, 0, I, I, I), (0, 0, 1, 1, -1)),
        ((0, I, I, I, 0), (0, -1, 1, 1, 0)),
        ((I, I, I, 0, 0), (1, -1, 1, 0, 0)),
    ]
    for r, (c_tup, s_tup) in enumerate(tri_table):
        for k in range(5):
            assert sp.simplify(c_tup[k] - I * (1 + c_tup[(k + 2) % 5] * c_tup[(k + 3) % 5])) == 0
        s_from_c = (-I * c_tup[0], I * c_tup[1], -I * c_tup[2], -I * c_tup[3], I * c_tup[4])
        assert s_from_c == s_tup, f"Mismatch at r={r}: {s_from_c} vs {s_tup}"
        ms = stokes_mats(*s_tup)
        assert mat_simplify(ms[0] * ms[1] * ms[2] * ms[3] * ms[4] * ms[5] - EYE) == ZERO

    # r=0 reality and 4-ray reduction
    S0, S1, S2, J3_, Sm2, Sm1 = stokes_mats(1, -1, 0, 0, -1)
    assert S2 == EYE and Sm2 == EYE
    assert mat_simplify(S0 * S1 * J3_ * Sm1 - EYE) == ZERO

    # Verify 5-fold rotation matrix conjugation r=0 -> r=1
    K = -SIG2
    assert mat_simplify(K * K - EYE) == ZERO
    assert mat_simplify(M_MAT * K - SIG3 * M_MAT) == ZERO
    assert mat_simplify(K * SIG3 * K + SIG3) == ZERO
    assert mat_simplify(K * J3 - I * EYE) == ZERO
    S0_1, S1_1, S2_1, J3_1, Sm2_1, Sm1_1 = stokes_mats(1, 0, 0, 1, -1)
    assert mat_simplify(K * S1 * K - S0_1) == ZERO
    assert mat_simplify(K * S2 * K - S1_1) == ZERO
    assert mat_simplify(K * Sm1 * K - Sm2_1) == ZERO
    assert mat_simplify(K * S0 * K - Sm1_1) == ZERO
    assert mat_simplify(K.inv() * J3 * (-I * EYE) - EYE) == ZERO
    assert mat_simplify((-I * EYE).inv() * K - J3) == ZERO
    assert mat_simplify(S2_1 - EYE) == ZERO

    # Verify 5-fold rotation on theta, Psi_1, H_I, and y
    w5_q = sp.exp(I * pi / 10)
    w5_h = sp.exp(I * pi / 5)
    w5 = sp.exp(2 * I * pi / 5)
    assert sp.simplify(w5_q**2 - w5_h) == 0
    assert sp.simplify(w5_h**2 - w5) == 0
    assert sp.simplify(w5_h**5 + 1) == 0
    assert sp.simplify(w5**5 - 1) == 0

    a1, b1, c1_ = sp.symbols("a1 b1 c1_")
    Psi1 = sp.Matrix([[a1, b1], [c1_, -a1]])
    D_q = sp.diag(w5_q, w5_q**(-1))
    Psi1_rot = w5**(-1) * SIG3 * D_q * Psi1 * D_q.inv() * SIG3
    H_orig = I * b1
    H_rot = I * Psi1_rot[0, 1]
    assert sp.simplify(H_rot - w5**2 * H_orig) == 0

    # Check y_r(s) = w5**(-r) * y(w5**(2r)*s) solves P_I and verify full 5-fold Stokes orbit
    s, y0_s = sp.symbols("s y0_s")
    for r in range(5):
        u = w5**(2 * r) * s
        yr = w5**(-r) * y0_s
        ypp_r = w5**(3 * r) * (6 * y0_s**2 + u)
        assert sp.simplify(ypp_r - 6 * yr**2 - s) == 0
    s_cur = (1, -1, 0, 0, -1)
    for r in range(5):
        c_tup, s_exp = tri_table[r]
        assert s_cur == s_exp, f"5-fold orbit mismatch at r={r}: {s_cur} vs {s_exp}"
        S0c, S1c, S2c, _, Sm2c, Sm1c = stokes_mats(*s_cur)
        # Apply K conjugation mapping (S1,S2,J3,Sm2,Sm1,S0) -> (S0',S1',S2',J3,Sm2',Sm1')
        S0n = mat_simplify(K * S1c * K)
        S1n = mat_simplify(K * S2c * K)
        Sm2n = mat_simplify(K * Sm1c * K)
        Sm1n = mat_simplify(K * S0c * K)
        # S2n follows from Sm2c * K -> S2' = K * Sm2c * K? Wait: check cyclic product!
        S2n = mat_simplify((S0n * S1n).inv() * (J3_ * Sm2n * Sm1n).inv())
        s_cur = (S0n[0, 1], S1n[1, 0], S2n[0, 1], Sm2n[0, 1], Sm1n[1, 0])
    assert s_cur == tri_table[0][1], f"5-fold orbit did not close: {s_cur}"
    print("[PASS] 3. Tritronquee/tronquee reductions and full 5-fold rotation orbit verified.")


def check_p1_lax_and_zero_curvature():
    s, z, lam = sp.symbols("s z lam")
    a1 = sp.Function("a1")(s)
    b1 = sp.Function("b1")(s)
    c1 = sp.Function("c1")(s)
    a2 = sp.Function("a2")(s)
    b2 = sp.Function("b2")(s)
    c2 = sp.Function("c2")(s)
    d2 = sp.Function("d2")(s)
    a3 = sp.Function("a3")(s)
    b3 = sp.Function("b3")(s)
    c3 = sp.Function("c3")(s)
    d3 = sp.Function("d3")(s)

    Psi1 = sp.Matrix([[a1, b1], [c1, -a1]])
    Psi2 = sp.Matrix([[a2, b2], [c2, d2]])
    Psi3 = sp.Matrix([[a3, b3], [c3, d3]])

    E = Psi1 / z + Psi2 / z**2 + Psi3 / z**3
    R = EYE + E
    R_inv = EYE - E + E**2 - E**3
    R_z = sp.diff(R, z)
    R_s = sp.diff(R, s)

    # Enforce det R = 1 through O(z**(-3))
    detR = R[0, 0] * R[1, 1] - R[0, 1] * R[1, 0]
    assert sp.simplify(laurent_coeff(detR, z, -1, max_neg=6)) == 0
    d2_expr = sp.solve(laurent_coeff(detR, z, -2, max_neg=6), d2)[0]
    d3_expr = sp.solve(laurent_coeff(detR.subs(d2, d2_expr), z, -3, max_neg=6), d3)[0]

    # Asymptotic factor derivatives using z = lam**2 to avoid branch ambiguity
    theta_lam = sp.Rational(4, 5) * lam**5 + s * lam
    theta_z_lam = sp.diff(theta_lam, lam) / (2 * lam)
    theta_s_lam = sp.diff(theta_lam, s)
    conj_sig3_lam = sp.Matrix([[0, -I / lam], [I * lam, 0]])
    Fz_lam = -SIG3 / (4 * lam**2) - theta_z_lam * conj_sig3_lam
    Fs_lam = -theta_s_lam * conj_sig3_lam
    # Verify only even powers of lam appear, then substitute lam**2 = z
    Fz = Fz_lam.applyfunc(lambda e: sp.expand(e).subs(lam**(-2), 1 / z).subs(lam**2, z))
    Fs = Fs_lam.applyfunc(lambda e: sp.expand(e).subs(lam**(-2), 1 / z).subs(lam**2, z))
    assert not Fz.has(lam) and not Fs.has(lam)

    K2 = mat_laurent_coeff(Fz, z, 2, max_neg=2)
    K1 = mat_laurent_coeff(Fz, z, 1, max_neg=2)
    K0 = mat_laurent_coeff(Fz, z, 0, max_neg=2)
    Km1 = mat_laurent_coeff(Fz, z, -1, max_neg=2)
    Kt1 = mat_laurent_coeff(Fs, z, 1, max_neg=2)
    Kt0 = mat_laurent_coeff(Fs, z, 0, max_neg=2)
    assert mat_simplify(Kt1 - K2 / 2) == ZERO
    assert mat_simplify(Kt0 - K1 / 2) == ZERO

    A_ser = R_z * R_inv + R * Fz * R_inv
    B_ser = R_s * R_inv + R * Fs * R_inv

    A2 = mat_laurent_coeff(A_ser, z, 2, max_neg=10)
    A1 = mat_laurent_coeff(A_ser, z, 1, max_neg=10)
    A0 = mat_laurent_coeff(A_ser, z, 0, max_neg=10)
    Am1 = mat_laurent_coeff(A_ser, z, -1, max_neg=10)
    B1 = mat_laurent_coeff(B_ser, z, 1, max_neg=10)
    B0 = mat_laurent_coeff(B_ser, z, 0, max_neg=10)
    Bm1 = mat_laurent_coeff(B_ser, z, -1, max_neg=10)
    Bm2 = mat_laurent_coeff(B_ser, z, -2, max_neg=10)

    # Solve Bm1 == 0 for b2, a2, and a1 (in terms of b1, b1')
    subs_det = {d2: d2_expr, d3: d3_expr}
    Bm1_d = Bm1.subs(subs_det).doit()
    a1_expr = sp.solve(Bm1_d[0, 1], a1)[0]
    b2_expr = sp.solve(Bm1_d[0, 0], b2)[0]
    a2_expr = sp.solve(Bm1_d[1, 0], a2)[0]
    assert mat_simplify(Bm1_d.subs(b2, b2_expr).subs(a2, a2_expr).subs(a1, a1_expr).doit()) == ZERO

    # Verify A2, A1, A0 = K0 - 2*Psi1_s, B1, B0
    A0_check = A0.subs({d2: d2_expr, d3: d3_expr}).subs(b2, b2_expr).subs(a2, a2_expr).subs(a1, a1_expr).doit()
    assert mat_simplify(A0_check - (K0 - 2 * sp.diff(Psi1, s).subs(a1, a1_expr).doit())) == ZERO
    assert mat_simplify(A2 - 2 * B1) == ZERO
    assert mat_simplify(A1 - 2 * B0) == ZERO

    # Solve Bm2[0, 0] == 0 for b3 (uses Psi_3 explicitly) and verify Bm2[0, 1] == 0
    Bm2_sub = Bm2.subs({d2: d2_expr, d3: d3_expr}).subs(b2, b2_expr).subs(a2, a2_expr).subs(a1, a1_expr).doit()
    b3_expr = sp.solve(Bm2_sub[0, 0], b3)[0]

    # Parametrize via H(s) = I*b1(s), y(s) = -H'(s)
    H = sp.Function("H")(s)
    y = sp.Function("y")(s)
    b1_H = -I * H
    # Replace derivatives of H from highest order downward
    def sub_H_derivs(expr):
        e = expr.subs(b1, b1_H).doit()
        for k in range(5, 0, -1):
            e = e.subs(sp.diff(H, s, k), -sp.diff(y, s, k - 1))
        e = e.subs(sp.Derivative(H, s), -y)
        return sp.simplify(sp.expand(e))

    # Zero curvature for (A, B) with A = A2*z^2 + A1*z + A0, B = B1*z + B0
    A_poly = (A2 * z**2 + A1 * z + (K0 - 2 * sp.diff(Psi1, s))).subs(a1, a1_expr).doit()
    B_poly = (B1 * z + B0).subs(a1, a1_expr).doit()
    F_curv = (sp.diff(A_poly, s) - sp.diff(B_poly, z) + A_poly * B_poly - B_poly * A_poly).applyfunc(sub_H_derivs)
    assert sp.simplify(F_curv[0, 1]) == 0
    c1p_expr = sp.solve(F_curv[0, 0], sp.diff(c1, s))[0]
    c1pp_expr = sp.diff(c1p_expr, s)
    F_curv_21 = sub_H_derivs(F_curv[1, 0].subs(sp.diff(c1, s, 2), c1pp_expr).subs(sp.diff(c1, s), c1p_expr))
    assert sp.simplify(F_curv_21 + I * (sp.diff(y, s, 3) - 12 * y * sp.diff(y, s) - 1)) == 0

    # Check Am1[0, 1] == 0 and Am1[0, 0] == (y''' - 12*y*y' - 1)/2 using Psi_3
    Am1_sub = Am1.subs({d2: d2_expr, d3: d3_expr}).subs(b2, b2_expr).subs(a2, a2_expr).subs(a1, a1_expr).subs(b3, b3_expr).doit().applyfunc(sub_H_derivs)
    Am1_sub = Am1_sub.applyfunc(
        lambda e: sub_H_derivs(e.subs(sp.diff(c1, s, 2), c1pp_expr).subs(sp.diff(c1, s), c1p_expr))
    )
    Bm2_01 = sub_H_derivs(Bm2_sub[0, 1]).subs(sp.diff(c1, s, 2), c1pp_expr).subs(sp.diff(c1, s), c1p_expr)
    assert sp.simplify(Bm2_01 + I * (sp.diff(y, s, 2) - 6 * y**2 - s) / 2) == 0
    assert sp.simplify(Am1_sub[0, 1] + I * (sp.diff(y, s, 2) - 6 * y**2 - s)) == 0
    assert sp.simplify(Am1_sub[0, 0] - sp.Rational(1, 2) * (sp.diff(y, s, 3) - 12 * y * sp.diff(y, s) - 1)) == 0

    # Gauge transformation to canonical Jimbo-Miwa / Flaschka-Newell Lax pair
    G = sp.Matrix([[1, 0], [I * H, 1]])
    A_tilde = (G * A_poly * G.inv()).applyfunc(sub_H_derivs)
    B_tilde = (G * B_poly * G.inv() + sp.diff(G, s) * G.inv()).applyfunc(sub_H_derivs)
    A_tilde_d = A_tilde.applyfunc(
        lambda e: sp.simplify(e.subs(sp.diff(c1, s, 2), c1pp_expr).subs(sp.diff(c1, s), c1p_expr))
    )
    d_expr = sp.Rational(1, 2) * sp.diff(y, s, 2) - 2 * y**2
    A_tilde_expected_d = sp.Matrix([
        [sp.diff(y, s), 2 * I * (z - y)],
        [-2 * I * (z**2 + y * z + d_expr), -sp.diff(y, s)],
    ])
    B_tilde_expected = sp.Matrix([[0, I], [-I * (z + 2 * y), 0]])
    assert mat_simplify(A_tilde_d - A_tilde_expected_d) == ZERO
    assert mat_simplify(B_tilde - B_tilde_expected) == ZERO

    # Determinant identity: verify -det(F_z) = theta_z^2 + 1/(16*z^2) and fix C_0 = 0, H_I
    neg_det_Fz = sp.expand(-Fz.det())
    theta_z_sq_lam = sp.expand(theta_z_lam**2 + sp.Rational(1, 16) / lam**4).subs(lam**(-2), 1 / z).subs(lam**2, z)
    assert sp.simplify(neg_det_Fz - theta_z_sq_lam) == 0
    neg_det_At = sp.expand(-A_tilde_d.det())
    # Verify A_poly alone has nonzero zero-curvature residual off-shell (requires y''' = 12yy' + 1)
    assert F_curv_21 != 0
    neg_det_rhs = sp.expand(theta_z_lam**2 + (K2 * (-Psi1)).trace()).subs(lam**(-2), 1 / z).subs(lam**2, z).subs(b1, b1_H)
    neg_det_rhs_exp = sp.expand(neg_det_rhs)
    assert sp.simplify(sp.Poly(neg_det_At, z).nth(3) - neg_det_rhs_exp.coeff(z, 3)) == 0
    assert sp.simplify(sp.Poly(neg_det_At, z).nth(2) - neg_det_rhs_exp.coeff(z, 2)) == 0
    eq_z1 = sp.simplify(sp.Poly(neg_det_At, z).nth(1) - neg_det_rhs_exp.coeff(z, 1))
    assert sp.simplify(eq_z1 - 2 * (sp.diff(y, s, 2) - 6 * y**2 - s)) == 0
    eq_z0 = sp.simplify(
        (sp.Poly(neg_det_At, z).nth(0) - neg_det_rhs_exp.coeff(z, 0)).subs(
            sp.diff(y, s, 2), 6 * y**2 + s
        )
    )
    H_expected = sp.Rational(1, 2) * sp.diff(y, s)**2 - 2 * y**3 - s * y
    assert sp.simplify(eq_z0 - 2 * (H_expected - H)) == 0

    # Direct zero-curvature check on canonical (A_tilde, B_tilde)
    A_can = sp.Matrix([
        [sp.diff(y, s), 2 * I * (z - y)],
        [-2 * I * (z**2 + y * z + y**2 + s / 2), -sp.diff(y, s)],
    ])
    zc = sp.diff(A_can, s) - sp.diff(B_tilde_expected, z) + A_can * B_tilde_expected - B_tilde_expected * A_can
    assert mat_simplify(zc - (sp.diff(y, s, 2) - 6 * y**2 - s) * SIG3) == ZERO

    # Hamiltonian derivative identity H_I'(s) = -y(s)
    Hp = sp.expand(sp.diff(H_expected, s))
    assert sp.simplify(Hp + y - sp.diff(y, s) * (sp.diff(y, s, 2) - 6 * y**2 - s)) == 0

    # Flaschka-Newell / Kapaev lambda = zeta^(1/2) form W = lam^(sig3/2) * Psi_tilde(lam^2)
    D_lam = sp.diag(lam**sp.Rational(1, 2), lam**sp.Rational(-1, 2))
    A_lam = sp.diff(D_lam, lam) * D_lam.inv() + 2 * lam * D_lam * A_can.subs(z, lam**2) * D_lam.inv()
    B_lam = D_lam * B_tilde_expected.subs(z, lam**2) * D_lam.inv()
    A_lam_exp = sp.Matrix([
        [2 * sp.diff(y, s) * lam + 1 / (2 * lam), 4 * I * (lam**4 - y * lam**2)],
        [-4 * I * (lam**4 + y * lam**2 + y**2 + s / 2), -2 * sp.diff(y, s) * lam - 1 / (2 * lam)],
    ])
    B_lam_exp = sp.Matrix([[0, I * lam], [-I * (lam**2 + 2 * y) / lam, 0]])
    assert mat_simplify(A_lam - A_lam_exp) == ZERO
    assert mat_simplify(B_lam - B_lam_exp) == ZERO
    zc_lam = sp.diff(A_lam, s) - sp.diff(B_lam, lam) + A_lam * B_lam - B_lam * A_lam
    assert mat_simplify(zc_lam - 2 * lam * (sp.diff(y, s, 2) - 6 * y**2 - s) * SIG3) == ZERO
    print("[PASS] 4. Full P_I Lax pair (Psi_1, Psi_2, Psi_3), zero curvature == 0, H_I' = -y, lambda-form.")


def check_p1_tritronquee_asymptotics():
    sqrt6 = mp.sqrt(6)
    k_max = 12
    gamma = [mp.mpf(1)]
    for k in range(1, k_max + 1):
        conv = sum(gamma[j] * gamma[k - j] for j in range(1, k))
        gk = -mp.mpf((5 * k - 6) * (5 * k - 4)) / (8 * sqrt6) * gamma[k - 1] - conv / 2
        gamma.append(gk)

    assert abs(gamma[1] - 1 / (8 * sqrt6)) < mp.mpf("1e-44")
    assert abs(gamma[2] + mp.mpf(49) / 768) < mp.mpf("1e-43")
    assert abs(-gamma[1] / sqrt6 + mp.mpf(1) / 48) < mp.mpf("1e-44")
    assert abs(-gamma[2] / sqrt6 - mp.mpf(49) / (768 * sqrt6)) < mp.mpf("1e-43")

    def eval_series(s_val):
        t = -s_val
        y_v = yp_v = ypp_v = h_int = mp.mpc(0)
        for k in range(k_max + 1):
            c = -gamma[k] / sqrt6
            p = mp.mpf(1 - 5 * k) / 2
            y_v += c * t**p
            yp_v += -c * p * t**(p - 1)
            ypp_v += c * p * (p - 1) * t**(p - 2)
            h_int += c * t**(p + 1) / (p + 1)
        h_v = yp_v**2 / 2 - 2 * y_v**3 - s_val * y_v
        return y_v, yp_v, ypp_v, h_v, h_int

    test_points = [
        mp.mpf(-100),
        mp.mpf(100) * mp.j,  # arg(-s) = -pi/2
        mp.mpf(100) * mp.exp(2 * mp.pi * mp.j / 5),  # arg(-s) = -3pi/5
    ]
    max_ode_res = mp.mpf(0)
    max_ham_res = mp.mpf(0)
    for s_val in test_points:
        y_v, yp_v, ypp_v, h_v, h_int = eval_series(s_val)
        ode_res = abs(ypp_v - 6 * y_v**2 - s_val)
        ham_res = abs(h_v - h_int)
        max_ode_res = max(max_ode_res, ode_res)
        max_ham_res = max(max_ham_res, ham_res)
        assert ode_res < mp.mpf("1e-35"), f"ODE residual too large at s={s_val}: {ode_res}"
        assert ham_res < mp.mpf("1e-35"), f"Ham residual too large at s={s_val}: {ham_res}"

    # Test rotated tritronquee y_1(s) = w5^(-1) * y_0(w5^2 * s) at arg(s) = -pi/5
    w5 = mp.exp(2 * mp.pi * mp.j / 5)
    s_rot = mp.mpf(100) * mp.exp(-mp.pi * mp.j / 5)
    y0, yp0, ypp0, _, _ = eval_series(w5**2 * s_rot)
    y1 = w5**(-1) * y0
    ypp1 = w5**3 * ypp0
    rot_res = abs(ypp1 - 6 * y1**2 - s_rot)
    assert rot_res < mp.mpf("1e-35"), f"Rotated ODE residual too large: {rot_res}"
    print(f"[PASS] 5. mpmath (dps=45) P_I tritronquee series: max ODE res={mp.nstr(max_ode_res, 4)}, max Ham res={mp.nstr(max_ham_res, 4)}, rot res={mp.nstr(rot_res, 4)}.")


def check_p12_model_and_asymptotics():
    # Decay sign check: cos(7/2 * 2pi/3) = +1/2 > 0 vs cos(7/2 * 6pi/7) = -1 < 0
    assert sp.simplify(sp.cos(sp.Rational(7, 2) * 2 * pi / 3) - sp.Rational(1, 2)) == 0
    assert sp.simplify(sp.cos(sp.Rational(7, 2) * 6 * pi / 7) + 1) == 0
    assert sp.simplify(sp.cos(sp.Rational(7, 2) * 0) - 1) == 0

    # Airy jump cyclic product, P_I^(2) sector matrices E_1..E_4, and branch cut consistency
    J1, J2, J3_, J4 = sp.Matrix([[1, 1], [0, 1]]), sp.Matrix([[1, 0], [-1, 1]]), J3, sp.Matrix([[1, 0], [-1, 1]])
    assert mat_simplify(J1 * J2 * J3_ * J4 - EYE) == ZERO
    E4_2, E1_2, E2_2, E3_2 = EYE, J1, J1 * J2, J1 * J2 * J3_
    assert mat_simplify(E3_2 - J4.inv()) == ZERO
    assert mat_simplify(E4_2 * J1 * E1_2.inv() - EYE) == ZERO
    assert mat_simplify(E1_2 * J2 * E2_2.inv() - EYE) == ZERO
    assert mat_simplify(E2_2 * J3_ * E3_2.inv() - EYE) == ZERO
    assert mat_simplify(E3_2 * J4 * E4_2.inv() - EYE) == ZERO

    s, t, z = sp.symbols("s t z")
    y = sp.Function("y")(s, t)
    ys = sp.diff(y, s)
    yss = sp.diff(y, s, 2)
    ysss = sp.diff(y, s, 3)
    yssss = sp.diff(y, s, 4)

    # Branch cut theta_+ + theta_- == 0 on Gamma_3
    r = sp.Symbol("r", positive=True)
    def theta2(arg_val):
        zp = lambda nu: r**nu * sp.exp(I * nu * arg_val)
        return sp.Rational(1, 105) * zp(sp.Rational(7, 2)) - sp.Rational(1, 3) * t * zp(sp.Rational(3, 2)) + s * zp(sp.Rational(1, 2))
    assert sp.simplify(theta2(-pi) + theta2(pi)) == 0

    # P_I^(2) Lax pair (A^(2), B^(2), C^(2))
    P = sp.Rational(1, 30) * (z**2 + y * z + sp.Rational(3, 2) * y**2 + sp.Rational(1, 4) * yss - 15 * t)
    Q = -sp.Rational(1, 2) * sp.diff(P, s)
    R = (z - 2 * y) * P - sp.Rational(1, 2) * sp.diff(P, s, 2)
    A2 = sp.Matrix([[Q, I * P], [-I * R, -Q]])
    B2 = sp.Matrix([[0, I], [-I * (z - 2 * y), 0]])

    Pt = -sp.Rational(1, 3) * (z + y)
    Qt = -sp.Rational(1, 2) * sp.diff(Pt, s)
    Rt = (z - 2 * y) * Pt - sp.Rational(1, 2) * sp.diff(Pt, s, 2)
    C2 = sp.Matrix([[Qt, I * Pt], [-I * Rt, -Qt]])
    assert mat_simplify(C2 - sp.Matrix([
        [ys / 6, -I * (z + y) / 3],
        [I * (z**2 - y * z - 2 * y**2 - yss / 2) / 3, -ys / 6],
    ])) == ZERO

    # Determinant fixes all integration constants in P_I^(2) ODE
    theta2_z_sq = (sp.Rational(1, 30) * z**sp.Rational(5, 2) - sp.Rational(1, 2) * t * z**sp.Rational(1, 2) + sp.Rational(1, 2) * s * z**sp.Rational(-1, 2))**2
    theta2_z_sq_poly = sp.expand(theta2_z_sq)
    neg_det_A2 = sp.expand(-A2.det())
    ode_expr = t * y - (sp.Rational(1, 6) * y**3 + sp.Rational(1, 24) * (ys**2 + 2 * y * yss) + sp.Rational(1, 240) * yssss) - s
    assert sp.simplify(sp.Poly(neg_det_A2, z).nth(5) - sp.Rational(1, 900)) == 0
    assert sp.simplify(sp.Poly(neg_det_A2, z).nth(4)) == 0
    assert sp.simplify(sp.Poly(neg_det_A2, z).nth(3) + sp.Rational(1, 30) * t) == 0
    assert sp.simplify(sp.Poly(neg_det_A2, z).nth(2) - (sp.Rational(1, 30) * s + sp.Rational(1, 30) * ode_expr)) == 0
    assert sp.simplify(sp.expand(theta2_z_sq_poly).coeff(z, 2) - sp.Rational(1, 30) * s) == 0

    # Zero-curvature (A^(2), B^(2)) gives d/ds(ode_expr) == 0
    zc_AB = sp.diff(A2, s) - sp.diff(B2, z) + A2 * B2 - B2 * A2
    assert mat_simplify(zc_AB + sp.Matrix([[0, 0], [I * sp.diff(ode_expr, s), 0]])) == ZERO

    # Zero-curvature (C^(2), B^(2)) gives KdV
    kdv_expr = sp.diff(y, t) + y * ys + sp.Rational(1, 12) * ysss
    zc_CB = sp.diff(C2, s) - sp.diff(B2, t) + C2 * B2 - B2 * C2
    assert mat_simplify(zc_CB - sp.Matrix([[0, 0], [-2 * I * kdv_expr, 0]])) == ZERO

    # Zero-curvature (A^(2), C^(2)) vanishes modulo KdV + P_I^(2) + s-derivatives
    zc_AC = (sp.diff(A2, t) - sp.diff(C2, z) + A2 * C2 - C2 * A2)
    # Build substitutions from highest derivatives downward
    t_subs = []
    kdv_rhs = -y * ys - sp.Rational(1, 12) * ysss
    for k in range(5, -1, -1):
        t_subs.append((sp.diff(y, s, k, t, 1), sp.diff(kdv_rhs, s, k)))
    # Also check linearized KdV invariance of ode_expr
    ode_kdv_check = (sp.diff(ode_expr, t) + y * sp.diff(ode_expr, s) + sp.Rational(1, 12) * sp.diff(ode_expr, s, 3))
    for lhs_d, rhs_d in t_subs:
        ode_kdv_check = ode_kdv_check.subs(lhs_d, rhs_d)
    assert sp.simplify(sp.expand(ode_kdv_check)) == 0

    y4_rhs = 240 * (t * y - s - sp.Rational(1, 6) * y**3 - sp.Rational(1, 24) * (ys**2 + 2 * y * yss))
    s_subs = [(sp.diff(y, s, k), sp.diff(y4_rhs, s, k - 4)) for k in range(7, 3, -1)]
    for i in range(2):
        for j in range(2):
            e = zc_AC[i, j]
            for lhs_d, rhs_d in t_subs:
                e = e.subs(lhs_d, rhs_d)
            e = sp.expand(e)
            for lhs_d, rhs_d in s_subs:
                e = sp.expand(e.subs(lhs_d, rhs_d))
            # Apply s_subs once more in case differentiating y4_rhs introduced lower-order >=4 terms
            for lhs_d, rhs_d in s_subs:
                e = sp.expand(e.subs(lhs_d, rhs_d))
            assert sp.simplify(e) == 0, f"(A^(2), C^(2)) residual at ({i},{j}): {e}"

    # Exact rational series for y(s, 0) = sum eta_k r^(1 - 7k), r = (-6s)^(1/3)
    def s_add(a, b):
        out = dict(a)
        for m, v in b.items():
            nv = out.get(m, sp.Integer(0)) + v
            if nv != 0:
                out[m] = nv
            elif m in out:
                del out[m]
        return out

    def s_scale(a, fac):
        if fac == 0:
            return {}
        return {m: v * fac for m, v in a.items()}

    def s_mul(a, b, min_exp):
        out = {}
        for m1, v1 in a.items():
            for m2, v2 in b.items():
                m = m1 + m2
                if m >= min_exp:
                    out[m] = out.get(m, sp.Integer(0)) + v1 * v2
        return {m: v for m, v in out.items() if v != 0}

    def s_deriv(a):
        # d/ds = -2 * r^(-2) * d/dr
        return {m - 3: -2 * m * v for m, v in a.items() if m != 0}

    k_max = 10
    eta = [sp.Rational(1)]
    for k in range(1, k_max + 1):
        target = 3 - 7 * k
        yc = {1 - 7 * j: eta[j] for j in range(k)}
        y1 = s_deriv(yc)
        y2 = s_deriv(y1)
        y4 = s_deriv(s_deriv(y2))
        t1 = s_scale(s_mul(yc, s_mul(yc, yc, target - 5), target), sp.Rational(1, 6))
        t2 = s_scale(s_add(s_mul(y1, y1, target), s_scale(s_mul(yc, y2, target), 2)), sp.Rational(1, 24))
        t3 = s_scale(y4, sp.Rational(1, 240))
        lhs_s = s_add(s_add(t1, t2), t3)
        eta.append(-2 * lhs_s.get(target, sp.Integer(0)))

    assert eta[0] == 1 and eta[1] == 1 and eta[2] == -21
    # Verify exact cancellation of all coefficients k = 0..k_max
    y_full = {1 - 7 * j: eta[j] for j in range(k_max + 1)}
    y1f = s_deriv(y_full)
    y2f = s_deriv(y1f)
    y4f = s_deriv(s_deriv(y2f))
    min_all = 3 - 7 * k_max
    res_full = s_add(
        s_add(
            s_scale(s_mul(y_full, s_mul(y_full, y_full, min_all - 5), min_all), sp.Rational(1, 6)),
            s_scale(s_add(s_mul(y1f, y1f, min_all), s_scale(s_mul(y_full, y2f, min_all), 2)), sp.Rational(1, 24)),
        ),
        s_scale(y4f, sp.Rational(1, 240)),
    )
    res_full = s_add(res_full, {3: sp.Rational(-1, 6)})
    for k in range(k_max + 1):
        assert res_full.get(3 - 7 * k, 0) == 0

    # High-precision mpmath (dps=45) test at t=0, s = -200 and +200
    eta_mp = [mp.mpf(int(e.p)) / mp.mpf(int(e.q)) for e in eta]
    max_p12_res = mp.mpf(0)
    for s_val in (mp.mpf(-200), mp.mpf(200)):
        r_val = -mp.sign(s_val) * (abs(6 * s_val) ** (mp.mpf(1) / 3))
        yv = y1v = y2v = y4v = mp.mpf(0)
        for k, ck in enumerate(eta_mp):
            m = 1 - 7 * k
            yv += ck * r_val**m
            c1 = -2 * m * ck
            y1v += c1 * r_val**(m - 3)
            c2 = -2 * (m - 3) * c1
            y2v += c2 * r_val**(m - 6)
            c3 = -2 * (m - 6) * c2
            c4 = -2 * (m - 9) * c3
            y4v += c4 * r_val**(m - 12)
        res = yv**3 / 6 + (y1v**2 + 2 * yv * y2v) / 24 + y4v / 240 + s_val
        max_p12_res = max(max_p12_res, abs(res))
        assert abs(res) < mp.mpf("1e-35"), f"P_I^(2) residual too large at s={s_val}: {res}"
    print(f"[PASS] 6. P_I^(2) model, Lax pairs (A,B,C), ODE, KdV, and mpmath (dps=45) asymptotics: max res={mp.nstr(max_p12_res, 4)}.")


def check_gluing():
    r = sp.Symbol("r", positive=True)
    zp_q = r**sp.Rational(1, 4) * sp.exp(-I * pi / 4)
    zm_q = r**sp.Rational(1, 4) * sp.exp(I * pi / 4)
    zeta_p_mat = sp.diag(zp_q, zp_q**(-1))
    zeta_m_inv = sp.diag(zm_q**(-1), zm_q)
    assert mat_simplify(zeta_m_inv * (I * SIG3) * zeta_p_mat - EYE) == ZERO

    # Branch exponential cancellation across Sigma_3 when phi_+ + phi_- = 0
    phi_p = sp.Symbol("phi_p")
    phi_m = -phi_p
    ep = sp.diag(sp.exp(phi_p), sp.exp(-phi_p))
    em_inv = sp.diag(sp.exp(-phi_m), sp.exp(phi_m))
    assert mat_simplify(em_inv * J3 * ep - J3) == ZERO

    # Matching exponents for P_I (N^(-1/5)) and P_I^(2) (N^(-1/7))
    N = sp.Symbol("N", positive=True)
    f = sp.Symbol("f")
    a1, b1, c1 = sp.symbols("a1 b1 c1")
    Psi1 = sp.Matrix([[a1, b1], [c1, -a1]])

    D5 = sp.diag(N**sp.Rational(1, 10), N**sp.Rational(-1, 10))
    err5 = mat_simplify(D5 * (Psi1 / (N**sp.Rational(2, 5) * f)) * D5.inv())
    assert err5 == sp.Matrix([
        [a1 / (N**sp.Rational(2, 5) * f), b1 / (N**sp.Rational(1, 5) * f)],
        [c1 / (N**sp.Rational(3, 5) * f), -a1 / (N**sp.Rational(2, 5) * f)],
    ])

    D7 = sp.diag(N**sp.Rational(1, 14), N**sp.Rational(-1, 14))
    err7 = mat_simplify(D7 * (Psi1 / (N**sp.Rational(2, 7) * f)) * D7.inv())
    assert err7 == sp.Matrix([
        [a1 / (N**sp.Rational(2, 7) * f), b1 / (N**sp.Rational(1, 7) * f)],
        [c1 / (N**sp.Rational(3, 7) * f), -a1 / (N**sp.Rational(2, 7) * f)],
    ])
    # CV2007 P_I^(2) soft-edge gluing constants: phi(z) = (2*pi/7)*c*(z - x*)^(7/2), (105*phi)^(2/7)
    c_rho, x_star, z_s = sp.symbols("c_rho x_star z_s", positive=True)
    c0_phi = 2 * pi * c_rho / 7
    phi_edge = c0_phi * z_s**sp.Rational(7, 2)
    f_edge = (105 * phi_edge)**sp.Rational(2, 7)
    assert sp.simplify(sp.Rational(1, 105) * f_edge**sp.Rational(7, 2) - phi_edge) == 0
    print("[PASS] 7. Gluing prefactor E jump cancellation, N^(-1/5), N^(-1/7) matching errors, and CV2007 constants.")


if __name__ == "__main__":
    check_normalization()
    check_kapaev_manifold()
    check_tritronquee_and_rotation()
    check_p1_lax_and_zero_curvature()
    check_p1_tritronquee_asymptotics()
    check_p12_model_and_asymptotics()
    check_gluing()
    print("\nALL CHECKS PASSED.")
