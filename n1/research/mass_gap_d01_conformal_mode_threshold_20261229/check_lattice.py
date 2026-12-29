#!/usr/bin/env python3
"""The weighted inequality (7) of threshold.md on a discretized instanton. Needs numpy only.

Doublet: the zero mode, where the continuum inequality is an equality. The ratio gradient/curvature must
tend to 1 with the size rho in lattice units. Adjoint: the mode F eta, where the ratio stays below 1.
Everything is computed on Z^4 with forward differences, parallel transporters and actual plaquettes.
A finite illustration, not a proof.   check_lattice.py [--jobs N]
"""
import argparse
import itertools
from concurrent.futures import ProcessPoolExecutor
import numpy as np

SIG = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1.+0j, -1])]
ONE = np.eye(2)
E4 = [-1j*s for s in SIG]+[ONE+0j]                 # gamma_i gamma_j acts as E_i^dagger E_j on this chirality
EB = [x.conj().T for x in E4]
PAIRS = list(itertools.combinations(range(4), 2))


def shift(f, i, s): return np.roll(f, -s, axis=i)
def dag(u): return np.swapaxes(u.conj(), -1, -2)


def expm(a):
    th = np.sqrt(np.maximum(np.linalg.det(a).real, 0))[..., None, None]
    return np.cos(th)*ONE+np.sinc(th/np.pi)*a


def run(task):
    rep, rho, n, frac = task
    ax = np.arange(n)-(n-1)/2-.13
    X = np.stack(np.meshgrid(*[ax]*4, indexing='ij'), -1)
    r2 = (X**2).sum(-1)

    def pot(x, mu):
        M = sum(x[..., nu, None, None]*((E4[nu]@EB[mu]-E4[mu]@EB[nu])/2) for nu in range(4))
        return M/((x**2).sum(-1)+rho**2)[..., None, None]
    U = []
    for mu in range(4):
        u = np.broadcast_to(ONE, X.shape[:-1]+(2, 2)).astype(complex)
        for s in range(4):
            y = X.copy()
            y[..., mu] += (s+.5)/4
            u = u@expm(pot(y, mu)/4)
        U.append(u)
    R = U if rep == 'doublet' else [.5*np.einsum('aij,...jk,bkl,...il->...ab', np.array(SIG), u, np.array(SIG), u.conj(), optimize=True).real for u in U]
    core = r2 < (n/2-1.6)**2                        # away from the seam of the box
    G = []
    for i, j in PAIRS:
        P = U[i]@shift(U[j], i, 1)@dag(shift(U[i], j, 1))@dag(U[j])
        th = np.arccos((np.trace(P, axis1=-2, axis2=-1).real/2).clip(-1, 1))
        v = np.stack([np.trace(P@s, axis1=-2, axis2=-1).imag/2 for s in SIG], -1)
        nrm = np.maximum(np.linalg.norm(v, axis=-1), 1e-300)
        G.append((4*np.sin(th/2)*core/nrm)[..., None]*v)
    G = np.stack(G, -2)
    dual = np.stack([G[..., 5, :], -G[..., 4, :], G[..., 3, :], G[..., 2, :], -G[..., 1, :], G[..., 0, :]], -2)
    pair = np.array([E4[i]@EB[j] for i, j in PAIRS])
    if rep == 'doublet':
        w = np.zeros((n,)*4+(2, 2), complex)
        w[..., 0, 1], w[..., 1, 0] = 1, -1
        w *= (r2+rho**2)[..., None, None]**-1.5
    else:
        w = np.einsum('kp,...ka->...pa', pair@np.array([1, .3j]), G)
    w = w*core[..., None, None]
    g = np.sqrt((abs(w)**2).sum((-1, -2)))
    w, g = w/g.max(), g/g.max()
    # the duality seen by this chirality is the one on which the curvature matrix does not vanish
    share = []
    for sg in (1, -1):
        q = (G+sg*dual)/2
        share.append(((abs(np.einsum('kpq,...ka->...pqa', pair, q))**2).sum(), sg))
    phi = np.sqrt((((G+max(share)[1]*dual)/2)**2).sum((-1, -2)))
    assert min(share)[0] < 1e-20*max(share)[0]
    t = np.linspace(1e-6, 1, 4001)
    mid = (t[1:]+t[:-1])/2
    m = np.clip(2*mid-1, 0, 1)
    I1, I2 = (np.concatenate([[0], np.cumsum(mid**(-1/3)*m**p*np.diff(t))]) for p in (1, 2))
    x = g/frac
    tail = 1.5*(np.maximum(x, 1)**(2/3)-1)
    f = (2/3)**.5*frac**(2/3)*np.where(x < 1, np.interp(x, t, I1), I1[-1]+tail)
    wt = frac**(4/3)*(2/3)*x**(2/3)*np.where(x < 1, np.interp(x, t, I2), I2[-1]+tail)      # eta(g) g^2
    grad = sum(((shift(f, i, 1)-f)**2).sum() for i in range(4))
    curv = (3/2 if rep == 'doublet' else 8/3)**.5*(phi*wt).sum()
    sob = 8*np.pi/6**.5*(f**4).sum()**.5
    return rep, rho, n, frac, sob/grad, grad/curv, (G**2).sum()/8/np.pi**2


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=4)
    tasks = [('doublet', 1.5, 16, .05), ('doublet', 2., 20, .05), ('doublet', 3., 28, .05), ('adjoint', 1.5, 16, .05), ('adjoint', 2., 20, .05), ('adjoint', 3., 28, .05)]
    with ProcessPoolExecutor(ap.parse_args().jobs) as ex:
        rows = list(ex.map(run, tasks))
    print('rep      rho  side  level | Sobolev/gradient  gradient/curvature  sum E/pi^2')
    for r in rows:
        print('%-8s %.1f  %3d   %.2f  |      %.3f             %.3f            %.3f' % r)
    d, a = [r for r in rows if r[0] == 'doublet'], [r for r in rows if r[0] == 'adjoint']
    assert all(r[4] < 1 for r in rows) and all(r[5] < .95 for r in a)
    dev = [(r[5]-1)*r[1]**2 for r in d]
    assert d[0][5] > d[1][5] > d[2][5] > 1 and max(dev) < .3+min(dev[1:])
    print('doublet: (ratio - 1) rho^2 =', ', '.join('%.3f' % z for z in dev))
    print('PASS')
