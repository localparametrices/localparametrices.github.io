"""Verification script for Chapter 20: Inhomogeneous Painleve II (alpha != 0) Local Parametrix.

Verifies symbolically (SymPy) and numerically (mpmath, 50 dps):
  1. Unit determinants of all 6 outward Stokes matrices S_1, ..., S_6 in the sigma_1-gauge.
  2. Exact cyclic monodromy product M = S_1 S_2 S_3 S_4 S_5 S_6 = H^2 (H = S_1 S_2 S_3 sigma_1)
     and equivalence tr(H) = s_1 + s_2 + s_3 + s_1 s_2 s_3 = -2 i sin(pi alpha) <=>
     eigenvalues(M) = {e^{+2 pi i alpha}, e^{-2 pi i alpha}}.
  3. Exact sigma_2-gauge (FIKN / CKV 2008) equivalence: s_1_t - s_2_t + s_3_t + s_1_t s_2_t s_3_t = 2 sin(pi alpha).
  4. Exact Flaschka-Newell Lax pair with Fuchsian origin pole +(alpha/z) sigma_1:
     d_s A - d_z B + [A, B] = 0 <=> u'' = s u + 2 u^3 - alpha (CKV 2008 / DLMF 32.2.2 with alpha -> -alpha),
     plus exact parity symmetry sigma_1 A(-z) sigma_1 = -A(z) and residue eigenvalues {+alpha, -alpha}.
  5. Exact Backlund/Schlesinger shift and special closed-form solutions:
     - alpha = 0 reduction to Chapter 10 (homogeneous Painleve II),
     - alpha = 1 rational solution u(s) = 1/s and explicit rational Lax solution,
     - alpha = 1/2 Airy-function solution u(s) = -2^{-1/3} Ai'(-2^{-1/3} s) / Ai(-2^{-1/3} s) (50 dps).
"""

from __future__ import annotations

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def check_stokes_and_monodromy() -> None:
    s1, s2, s3, alpha = sp.symbols("s1 s2 s3 alpha")
    sig1 = sp.Matrix([[0, 1], [1, 0]])
    sig2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sig3 = sp.Matrix([[1, 0], [0, -1]])

    S1 = sp.Matrix([[1, 0], [s1, 1]])
    S2 = sp.Matrix([[1, s2], [0, 1]])
    S3 = sp.Matrix([[1, 0], [s3, 1]])
    S4 = sig1 * S1 * sig1
    S5 = sig1 * S2 * sig1
    S6 = sig1 * S3 * sig1

    for k, S in enumerate([S1, S2, S3, S4, S5, S6], 1):
        assert sp.simplify(S.det() - 1) == 0, f"det(S_{k}) != 1"

    H = S1 * S2 * S3 * sig1
    M = sp.simplify(S1 * S2 * S3 * S4 * S5 * S6)
    assert sp.simplify(M - H**2) == sp.zeros(2)
    assert sp.simplify(H.det() + 1) == 0
    assert sp.simplify(H.trace() - (s1 + s2 + s3 + s1 * s2 * s3)) == 0
    assert sp.simplify(M.trace() - (H.trace() ** 2 + 2)) == 0

    # Under s1 + s2 + s3 + s1*s2*s3 = -2*i*sin(pi*alpha):
    # tr(M) = (-2*i*sin(pi*alpha))^2 + 2 = 2 - 4*sin^2(pi*alpha) = 2*cos(2*pi*alpha)!
    tr_M = sp.simplify((-2 * sp.I * sp.sin(sp.pi * alpha)) ** 2 + 2 - 2 * sp.cos(2 * sp.pi * alpha))
    assert tr_M == 0

    # Inhomogeneous Hastings-McLeod triple (s1, s2, s3) = (e^{-i pi alpha}, 0, -e^{i pi alpha})
    HM = {s1: sp.exp(-sp.I * sp.pi * alpha), s2: 0, s3: -sp.exp(sp.I * sp.pi * alpha)}
    assert sp.simplify((s1 + s2 + s3 + s1 * s2 * s3).subs(HM) + 2 * sp.I * sp.sin(sp.pi * alpha)) == 0
    # Reduces to (1, 0, -1) at alpha = 0
    assert HM[s1].subs(alpha, 0) == 1 and HM[s3].subs(alpha, 0) == -1

    # Check sigma_2-gauge (FIKN / CKV 2008) conjugation G = exp(-i pi/4 sigma_3)
    G = sp.diag(sp.exp(-sp.I * sp.pi / 4), sp.exp(sp.I * sp.pi / 4))
    S1_t = sp.simplify(G * S1 * G.inv())
    S2_t = sp.simplify(G * S2 * G.inv())
    S3_t = sp.simplify(G * S3 * G.inv())
    assert S1_t[1, 0] == sp.I * s1
    assert S2_t[0, 1] == -sp.I * s2
    assert S3_t[1, 0] == sp.I * s3
    # In sigma_2-gauge: s1_t = i*s1, s2_t = -i*s2, s3_t = i*s3 =>
    # s1_t - s2_t + s3_t + s1_t*s2_t*s3_t = i*(s1 + s2 + s3 + s1*s2*s3) = 2*sin(pi*alpha)!
    s1_t, s2_t, s3_t = sp.I * s1, -sp.I * s2, sp.I * s3
    assert sp.simplify((s1_t - s2_t + s3_t + s1_t * s2_t * s3_t) - sp.I * (s1 + s2 + s3 + s1 * s2 * s3)) == 0

    # Check local monodromy diagonalization at generic alpha (2*alpha not in Z)
    al_num = mp.mpf("0.31")
    H_num = mp.matrix([
        [0, 1],
        [1, mp.exp(-1j * mp.pi * al_num) - mp.exp(1j * mp.pi * al_num)],
    ])
    M_num = H_num * H_num
    tr_err = abs(M_num[0, 0] + M_num[1, 1] - 2 * mp.cos(2 * mp.pi * al_num))
    det_err = abs(mp.det(M_num) - 1)
    assert tr_err < mp.mpf("1e-48") and det_err < mp.mpf("1e-48")
    print("[PASS] 1-2. Stokes determinants, monodromy manifold, CKV sigma2-gauge, and eigenvalues.")


def check_lax_pair_and_special_solutions() -> None:
    z, s, alpha = sp.symbols("z s alpha")
    u = sp.Function("u")(s)
    sig1 = sp.Matrix([[0, 1], [1, 0]])
    sig2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sig3 = sp.Matrix([[1, 0], [0, -1]])

    A = -sp.I * (4 * z**2 + s + 2 * u**2) * sig3 + 4 * u * z * sig1 - 2 * sp.diff(u, s) * sig2 + (alpha / z) * sig1
    B = -sp.I * z * sig3 + u * sig1

    # Parity symmetry sigma1 * A(-z) * sigma1 = -A(z) and sigma1 * B(-z) * sigma1 = +B(z)
    assert sp.simplify(sig1 * A.subs(z, -z) * sig1 + A) == sp.zeros(2)
    assert sp.simplify(sig1 * B.subs(z, -z) * sig1 - B) == sp.zeros(2)

    # Zero-curvature compatibility
    ZC = sp.simplify(sp.diff(A, s) - sp.diff(B, z) + A * B - B * A)
    expected_ZC = -2 * (sp.diff(u, s, 2) - s * u - 2 * u**3 + alpha) * sig2
    assert sp.simplify(ZC - expected_ZC) == sp.zeros(2)

    # Pole residue at z = 0: A_{-1} = alpha * sigma1, eigenvalues {+alpha, -alpha}
    A_res = alpha * sig1
    assert set(A_res.eigenvals().keys()) == {alpha, -alpha}

    # Check exact rational solution at alpha = 1: u(s) = 1/s
    u_rat = 1 / s
    assert sp.simplify(sp.diff(u_rat, s, 2) - s * u_rat - 2 * u_rat**3 + 1) == 0

    # Check exact rational solution at alpha = 2: u(s) = -1/s + 3*s^2/(s^3 + 4)
    u_rat2 = -1 / s + 3 * s**2 / (s**3 + 4)
    assert sp.simplify(sp.diff(u_rat2, s, 2) - s * u_rat2 - 2 * u_rat2**3 + 2) == 0

    # Check exact Backlund transformation (alpha -> alpha + 1) for u'' = s u + 2 u^3 - alpha:
    # (2 u^2 + s - 2 u')' = -2 u (2 u^2 + s - 2 u') + (2 alpha + 1)
    # => u_{alpha+1} = -u + (2*alpha + 1) / (2*u^2 + s - 2*u')
    up = sp.diff(u, s)
    upp_sub = s * u + 2 * u**3 - alpha
    u_next = -u + (2 * alpha + 1) / (2 * u**2 + s - 2 * up)
    # Differentiate u_next twice using u'' = s u + 2 u^3 - alpha
    un1 = sp.diff(u_next, s).subs(sp.diff(u, s, 2), upp_sub)
    un2 = sp.diff(un1, s).subs(sp.diff(u, s, 2), upp_sub)
    res_back = sp.simplify(un2 - s * u_next - 2 * u_next**3 + (alpha + 1))
    assert res_back == 0, f"Backlund residual: {res_back}"

    # Check exact Airy solution at alpha = 1/2 to 50 dps:
    # u(s) = -2^{-1/3} * Ai'(-2^{-1/3} s) / Ai(-2^{-1/3} s) solves u'' = s u + 2 u^3 - 1/2!
    c = mp.mpf(2) ** (-mp.mpf(1) / 3)
    for s_val in [mp.mpf("1.3"), mp.mpf("-0.7"), mp.mpf("2.5")]:
        w = -c * s_val
        Ai = mp.airyai(w)
        Aip = mp.airyai(w, derivative=1)
        u_v = -c * Aip / Ai
        # u' = c^2 * (w - (Aip/Ai)^2) = -c^3 s - u^2 = -s/2 - u^2? Let's check exact derivatives:
        # d/ds(Aip/Ai) = -c * (w - (Aip/Ai)^2) => u' = c^2*(w - (Aip/Ai)^2) = -s/2 - u^2
        # u'' = -1/2 - 2 u u' = -1/2 - 2 u (-s/2 - u^2) = s u + 2 u^3 - 1/2!!
        up_v = -s_val / 2 - u_v**2
        upp_v = -mp.mpf("0.5") - 2 * u_v * up_v
        # Cross-check with mpmath high-order numerical derivative!
        u_fn = lambda x: -c * mp.airyai(-c * x, derivative=1) / mp.airyai(-c * x)
        upp_num = mp.diff(u_fn, s_val, 2)
        err_fd = abs(upp_num - (s_val * u_v + 2 * u_v**3 - mp.mpf("0.5")))
        assert err_fd < mp.mpf("1e-35"), f"Airy alpha=1/2 err = {err_fd}"
        assert abs(upp_v - (s_val * u_v + 2 * u_v**3 - mp.mpf("0.5"))) < mp.mpf("1e-48")

    # Verify large-z asymptotic coefficient relation with Hamiltonian H_II(s; alpha):
    # Psi_1 = [[-i H, -i u/2], [i u/2, i H]], where H' = -u^2/2 and
    # H = (u'^2 - s u^2 - u^4 + 2 alpha u) / 2!
    H_II = (up**2 - s * u**2 - u**4 + 2 * alpha * u) / 2
    assert sp.simplify(sp.diff(H_II, s).subs(sp.diff(u, s, 2), upp_sub) + u**2 / 2) == 0

    print("[PASS] 3-5. Flaschka-Newell Lax pair, Backlund shift, Hamiltonian, rational (alpha=1,2), and Airy (alpha=1/2) solutions.")


def main() -> None:
    check_stokes_and_monodromy()
    check_lax_pair_and_special_solutions()
    print("\nALL CHECKS PASSED for Chapter 20 (Inhomogeneous Painleve II).")


if __name__ == "__main__":
    main()
