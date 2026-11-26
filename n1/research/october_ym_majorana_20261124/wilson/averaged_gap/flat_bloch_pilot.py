"""Numerical full 81-alias checks with three adjoint colors and a thermal seam."""

from collections import defaultdict
from itertools import product
import mpmath
import numpy as np

from certify_flat_cell import paths


offsets = np.asarray(list(product((-1, 0, 1), repeat=4)))
by_end = defaultdict(list)
for layer in paths:
    for path in layer:
        end = max((b for a,b in path), key=lambda b: sum(abs(z) for z in b), default=(0,0,0,0))
        by_end[end].append(path)


def gram(q):
    out = np.zeros((81,81))
    for i,v in enumerate(offsets):
        a = by_end[tuple(v)]
        for j,w in enumerate(offsets):
            b = by_end[tuple(w)]
            out[i,j] = sum(q**len(p ^ t) for p in a for t in b)/(81*len(a)*len(b))
    return out


def eigenvalues(P, G, mass):
    p = (P[None,:]+2*np.pi*offsets)/3
    fine = (p[:,None,:]+2*np.pi*offsets[None,:,:])/3
    weights = np.prod(((1+2*np.cos(fine))/3)**2,axis=2)
    assert np.max(np.abs(weights.sum(axis=1)-1)) < 1e-12
    w = mass + np.sum(1-np.cos(fine),axis=2)
    v = np.sin(fine)
    denominator = w*w+np.sum(v*v,axis=2)
    scalar = (1+np.sum(weights*w/denominator,axis=1))/3
    c = np.sum((weights/denominator)[:,:,None]*v,axis=1)/3
    hermitian = scalar/(scalar*scalar + np.sum(c*c,axis=1))
    F = np.exp(1j*np.einsum('vi,ai->va', offsets,p))/9
    assert np.max(np.abs(np.einsum('va,vb->ab', F.conj(),F)-np.eye(81))) < 1e-12
    transformed = np.einsum('va,vb->ab', F.conj(),np.einsum('vw,wb->vb',G,F))
    return np.linalg.eigvalsh(np.diag(hermitian)+transformed)


if __name__ == '__main__':
    m = -1/2592
    for stiffness in (0.0, 1.0, 4.0):
        q = float(mpmath.besseli(3,stiffness)/mpmath.besseli(1,stiffness)) if stiffness else 0.
        G = gram(q)
        assert np.linalg.eigvalsh(G-np.ones((81,81))/(81*633))[0]>=-1e-12
        for labels in ((0,0,0,0),(7,2,11,3)):
            # The i sigma_3 temporal holonomy cancels the antiperiodic sign in both charged colors.
            minima = []
            for twist in (np.pi,0.,0.):
                P = (2*np.pi*np.asarray(labels) + np.asarray((0,0,0,twist)))/16
                spectrum = eigenvalues(P,G,m)
                assert len(spectrum)==81 and spectrum[0] >= 173/2052000-1e-12
                minima.append(float(spectrum[0]))
            print(stiffness,labels,'neutral and charged minimum eigenvalues:',*minima)
