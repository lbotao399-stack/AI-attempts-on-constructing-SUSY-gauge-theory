"""One-loop scalar potential for the regulator in sqcd_matching.md.

The Gauss rule below is numerical. See sqcd_interval.py for the separate
one-sided certificate. The optional range-two gluino filter acts only on
the summed Yukawa column. It leaves the kinetic matrix unchanged.
"""
import argparse
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.special import roots_legendre

op = run_path(str(Path(__file__).with_name("overlap.py")))


def gram(phi, generators):
    """Hermitian matrix Q, with the dW(T_a) real antisymmetric convention."""
    y = np.einsum("...i,aij->...aj", np.asarray(phi).conj(), 1j*generators)
    return 2*y @ y.conj().swapaxes(-1, -2)


def counterterm(phi, generators, g, i1, i2):
    """Real local potential for each input scalar, added with minus in the exponent."""
    q = gram(phi, generators)
    return (-2*i1*g**2*np.trace(q, axis1=-2, axis2=-1).real
            + i2*g**4*np.sum(abs(q)**2, axis=(-2, -1)))


def spin_laplacian(links, shape):
    """Positive nearest-neighbor Laplacian in an adjoint AP frame, without spin indices."""
    sites = prod(shape)
    d = links.shape[-1]
    if (len(shape) != 4 or any(s < 2 or s % 2 for s in shape)
            or links.shape != (sites, 4, d, d) or not np.isrealobj(links)
            or not np.allclose(links @ links.swapaxes(-1, -2), np.eye(d), rtol=0, atol=1.e-11)):
        raise ValueError("expected a four-torus with even sides and orthogonal color links")
    matrix = 8*np.eye(sites*d)
    for x, r in enumerate(np.ndindex(shape)):
        for mu in range(4):
            e = list(r)
            e[mu] = (e[mu]+1) % shape[mu]
            y = np.ravel_multi_index(e, shape)
            i, j = slice(d*x, d*(x+1)), slice(d*y, d*(y+1))
            u = links[x, mu] if e[mu] else -links[x, mu]
            matrix[i, j] -= u
            matrix[j, i] -= u.T
    return matrix


def filtered_matrix(dg, dw, phi, generators, y, adj_links, shape, alpha,
                    hessian=None, summed=False):
    """Full skew matrix. alpha=0 is the unmodified overlap.sqcd_matrix."""
    a = op["sqcd_matrix"](dg, dw, phi, generators, y, hessian=hessian, summed=summed)
    volume, d = len(phi), len(generators)
    if (volume != prod(shape) or adj_links.shape != (volume, 4, d, d)
            or not np.isreal(alpha) or not np.isfinite(alpha)):
        raise ValueError("inconsistent adjoint filtering data")
    lap = spin_laplacian(adj_links, shape)
    filt = np.eye(volume*d)+alpha*(lap @ lap)
    block = np.einsum("xayb,ij->xiayjb", filt.reshape(volume, d, volume, d),
                      np.eye(4)).reshape(4*volume*d, -1)
    n = block.shape[0]
    for r in ([n] if summed else [0, n]):
        sl = slice(r, r+n)
        a[sl, 2*n:] = block.T @ a[sl, 2*n:]
        a[2*n:, sl] = -a[sl, 2*n:].T
    return a


def symbols(p):
    """B, F and K at nonzero momentum. Last index of p runs over the axes."""
    u = 2*np.sin(p/2)**2
    c = u.sum(axis=-1)
    if np.any(c == 0):
        raise ValueError("zero mode must be treated separately")
    s = (np.sin(p)**2).sum(axis=-1)
    w = np.sqrt(1+c*c-(u*u).sum(axis=-1))
    diff = (c*c-(u*u).sum(axis=-1))/(1+w)
    return .5/c, s/(4*(diff+c)**2), 2*c


def pf_ratio(shape, phi, generators, g, alpha=0.):
    """Log of the constant-background Yukawa Pfaffian divided by its value at phi=0."""
    if len(shape) != 4:
        raise ValueError("expected four side lengths")
    momenta = np.stack(np.meshgrid(*[(2*np.arange(n)+1)*np.pi/n for n in shape],
                                     indexing="ij"), axis=-1).reshape(-1, 4)
    _, f, k = symbols(momenta)
    eig = np.linalg.eigvalsh(gram(phi, generators))
    return 2*np.log1p((g*g*f*(1+alpha*k*k)**2)[:, None]*np.maximum(0, eig)).sum()


def nodes(n):
    """Radial split of the positive momentum cube. Symmetry saves sixfold work."""
    x, w = roots_legendre(n)
    x, w = (1+x)/2, w/2
    t = np.array(list(combinations_with_replacement(range(n), 3)))
    a, b, c = t.T
    orbit = np.where(a == c, 1, np.where((a == b) | (b == c), 3, 6))
    r = np.column_stack((np.ones(len(a)), x[t]))
    z = np.prod(w[t], axis=1)*orbit
    for s, wt in zip(x, w, strict=True):
        u = 2*np.sin(np.pi*s*r/2)**2
        h = u.sum(axis=1)
        y = h*h-(u*u).sum(axis=1)
        shift = y/(1+np.sqrt(1+y))
        diff = (h*h+(2-h)*shift)/(4*h*(h+shift))
        yield 4*wt*s**3*z, 2*h, diff


def coefficients(n=32):
    """Return the coefficients of I1, I2 in ascending powers of the filter parameter."""
    i = np.zeros(3)
    j = np.zeros(5)
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer quadrature order >=2")
    for w, k, d in nodes(n):
        f = 1/k-d
        i[0] += np.sum(w*d)
        i[1] -= np.sum(w*2*f*k**2)
        i[2] -= np.sum(w*f*k**4)
        j[0] += np.sum(w*d*(f+1/k))
        for power, m in enumerate((4, 6, 4, 1), 1):
            j[power] -= np.sum(w*m*f**2*k**(2*power))
    return i, j


def matched(n=32):
    i, j = coefficients(n)
    root = 2*i[0]/(np.sqrt(i[1]**2-4*i[0]*i[2])-i[1])
    return root, np.polynomial.polynomial.polyval(root, j)


def potential(z, alpha=0., n=32):
    """Per massive eigenvalue, bare mismatch and residual after both subtractions."""
    if not np.isfinite(z) or z < 0 or not np.isfinite(alpha) or alpha < 0:
        raise ValueError("expected nonnegative finite z and alpha")
    raw = 0.
    rest = 0.
    for w, k, d in nodes(n):
        b, f = 1/k, 1/k-d
        v = alpha*k*k
        delta = d-f*v*(2+v)
        x = f*(1+v)**2
        log = np.log1p(z*delta/(1+z*x))
        raw += np.sum(w*2*log)
        # For small z*B, evaluate the subtracted integral as a series.
        result = 2*log-z*delta*(2-z*(b+x))
        small = z*np.maximum(b, x) < .125
        j = z*b[small]
        l = z*x[small]
        result[small] = sum(2*(-1)**(m+1)*(j**m-l**m)/m for m in range(3, 22))
        rest += np.sum(w*result)
    return raw, rest


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--order", type=int, default=32)
    cli.add_argument("--z", type=float, nargs="*", default=[.1, 1., 10.])
    args = cli.parse_args()
    try:
        i, j = coefficients(args.order)
        alpha, i2 = matched(args.order)
        print("Numerical quadrature. Use sqcd_interval.py for certified inequalities.")
        print(f"original  I1={i[0]:.13g} I2={j[0]:.13g}")
        print(f"filtered  alpha={alpha:.13g} I1=0 I2={i2:.13g}")
        for z in args.z:
            for name, a in (("original", 0.), ("filtered", alpha)):
                raw, sub = potential(z, a, args.order)
                print(f"{name}  z={z:g} raw={raw:.10g} subtracted={sub:.10g}")
    except ValueError as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
