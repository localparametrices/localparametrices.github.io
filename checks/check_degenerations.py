"""Checks for the exact arrows of the degeneration scheme (assets/degenerations.js).

Covers the arrows that are not already part of a chapter's own check script:
Bessel origin -> Bessel.
"""

import sys

import mpmath as mp

mp.mp.dps = 30
TOL = mp.mpf(10) ** (-25)


def bessel_fold():
    J = mp.besselj

    def K_origin(x, y, a, sg):
        # sg = +1: K(x, y); sg = -1: K(x, -y)
        return mp.sqrt(x * y) / 2 * (J(a + 0.5, x) * J(a - 0.5, y) - sg * J(a - 0.5, x) * J(a + 0.5, y)) / (x - sg * y)

    def K_hard(u, v, n):
        a, b = mp.sqrt(u), mp.sqrt(v)
        return (J(n, a) * b * J(n, b, 1) - a * J(n, a, 1) * J(n, b)) / (2 * (u - v))

    x, y, a = mp.mpf("1.3"), mp.mpf("2.1"), mp.mpf("0.35")
    for sg in (1, -1):
        lhs = K_origin(x, y, a, 1) + sg * K_origin(x, y, a, -1)
        assert abs(lhs - 2 * mp.sqrt(x * y) * K_hard(x * x, y * y, a - sg * 0.5)) < TOL
    print("[ok] Bessel origin -> Bessel (even and odd parts of the kernel)")


def main():
    bessel_fold()
    print("ALL CHECKS PASSED: degeneration scheme")
    return 0


if __name__ == "__main__":
    sys.exit(main())
