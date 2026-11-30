"""Exact Wilson commutator, trial squares, and flat spectral filter identities."""

from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"physical_period"))
from certify_check import adj


def main():
    pauli = (sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1))
    gamma = [sp.diag(1,1,-1,-1)] + [
        sp.zeros(2).row_join(sp.I*p).col_join((-sp.I*p).row_join(sp.zeros(2))) for p in pauli]
    links = [adj(tuple(sp.Rational(v,2) for v in values)) for values in
             ((1,1,1,1),(1,-1,1,1),(1,1,-1,1),(1,1,1,-1))]
    mass,penalty = -sp.Rational(1,2592),sp.Rational(3,7)
    D = (4+mass)*sp.eye(12)
    for i,link in enumerate(links):
        spin = (sp.eye(4)-gamma[i])/2
        seam = -1 if i==0 else 1
        D -= seam*(sp.kronecker_product(spin,link)+sp.kronecker_product(sp.eye(4)-spin,link.T))
    herm = (D+D.H)/2
    comm = (D*D.H-D.H*D).applyfunc(sp.expand)
    H = (herm+penalty*D.H*D).applyfunc(sp.expand)
    assert comm!=sp.zeros(12) and penalty>0
    assert all(herm[i,i]>sum(abs(herm[i,j]) for j in range(12) if j!=i) for i in range(12))
    assert comm==(2*((D-herm)*herm-herm*(D-herm))).applyfunc(sp.expand)
    phi = sp.Matrix([i%3-1+sp.I*(i%5-2) for i in range(12)])
    xi = ((sp.eye(12)-D*D.H/64)*phi).applyfunc(sp.expand)
    z = (D.H*xi).applyfunc(sp.expand)
    local = ((herm+penalty*D*D.H)*xi).applyfunc(sp.expand)
    assert (H*z-D.H*local-comm*xi/2).applyfunc(sp.expand)==sp.zeros(12,1)
    x = (D.inv()*phi).applyfunc(sp.expand)
    real = lambda v: sp.expand(v[0]).as_real_imag()[0]
    lhs = real(phi.H*x)+penalty*real(phi.H*phi)
    rhs = 2*real(local.H*phi)-real(z.H*H*z)+real((comm*xi).H*x)
    assert lhs-rhs==real((x-z).H*H*(x-z)) and lhs>rhs
    s,w,y = sp.symbols("s w y",nonzero=True)
    trial = (1-y)/s
    assert sp.simplify((w+penalty*s)*(2*trial-s*trial**2)-(w/s+penalty)*(1-y**2))==0
    print("Exact nonnormal Wilson commutator, positive trial remainder and free-mode polynomial passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
