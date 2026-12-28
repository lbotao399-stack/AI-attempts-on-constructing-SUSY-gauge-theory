"""Residual column dimensions and the fifteen translated sign products."""
from itertools import product
from unittest import TestCase, main

import numpy as np


def color(m, family):
    I = np.eye(m)
    p1 = np.array([[0, 1], [1, 0]])
    p2 = np.array([[0, -1j], [1j, 0]])
    p3 = np.diag([1, -1])
    if family == "Sp":
        base, imag = np.eye(2), [1j*p1, 1j*p2, 1j*p3]
    else:
        base = np.eye(1)
        imag = [1j*base] if family in ("U", "SU") else []
    stack = []
    for i in range(m):
        h = np.outer(I[i], I[i])
        if family == "SU":
            h = h-np.outer(I[-1], I[-1])
        if np.linalg.norm(h):
            stack.extend(np.kron(h, a) for a in imag)
        for j in range(i):
            t = np.outer(I[i], I[j])
            stack.append(np.kron(t-t.T, base))
            stack.extend(np.kron(t+t.T, a) for a in imag)
    return np.array(stack)


def logs(n, theta):
    grid = np.ogrid[:n, :n, :n, :n]
    p = [(2*np.pi*x+t)/n for x, t in zip(grid, theta, strict=True)]
    b = 3-sum(np.cos(x) for x in p)
    s2 = sum(np.sin(x)**2 for x in p)
    w = np.sqrt(s2+b*b)
    # Evaluate each small factor by the cancellation-free expression.
    a = s2/(2*w*(w+abs(b)))
    s = np.where(b < 0, a, 1-a)
    t = np.where(b > 0, a, 1-a)
    return np.log(s).sum(), np.log(t).sum()


class Residual(TestCase):
    def test_tables(self):
        count = 0
        for family, b in zip(("SO", "U", "SU", "Sp"), (1, 2, 2, 4), strict=True):
            for n in range(2, 7):
                g = color(n, family)
                for p in range(1, n+1):
                    v = np.eye(g.shape[-1])[:, :p*(1+(b == 4)):1+(b == 4)]
                    w = (g@v).reshape(len(g), -1)
                    k = np.linalg.matrix_rank(np.column_stack([w.real, w.imag]))
                    h = len(color(n-p, family))
                    self.assertEqual(len(g)-k, h)
                    for f in (p, p+1, p+3):
                        s = (p+(b*p*(p-1))//2+b*p*(f-p)
                             +int(family == "SU" and n == p))
                        self.assertEqual(b*n*f-k, s+b*(n-p)*(f-p))
                        count += 1
        print("real tangent and light dimension comparisons", count)

    def test_corners(self):
        theta = np.array([.4, -.2, .57, .74])
        errors = []
        for n in (4, 8, 16, 24, 32, 36):
            s, t = np.subtract(logs(n, theta), logs(n, np.full(4, np.pi)))
            errors.append(float(t-15*s))
        self.assertLess(abs(errors[-1]), 1e-6)
        self.assertGreater(abs(errors[0]), 1e-3)
        ratios = []
        for n, steps in product((4, 8, 12), (1e-2, 1e-3)):
            a = logs(n, theta*steps)[1]
            b = logs(n, theta*steps/2)[1]
            ratios.append((a-b)*2/np.log(2))
        np.testing.assert_allclose(ratios, 60, atol=.005)
        print("errors in the logarithm", errors, "squared exponents", ratios)


if __name__ == "__main__":
    main()
