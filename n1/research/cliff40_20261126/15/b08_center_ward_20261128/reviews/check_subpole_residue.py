"""Check the spin traces, angular Ward residue and suppressed plane eigenvalue."""

from math import factorial

import sympy as sp
from sympy.physics.matrices import msigma


def check():
    gamma0 = sp.kronecker_product(msigma(3), sp.eye(2))
    gamma = [sp.kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3)]
    w, h = sp.symbols("w h", real=True, nonzero=True)
    momentum = sp.symbols("k1:4", real=True)
    ecoef = sp.symbols("e1:4", real=True)
    bcoef = sp.symbols("b1:4", real=True)
    spatial = sum((s*g for s,g in zip(momentum,gamma)), sp.zeros(4))
    pole = (sp.eye(4)+(w*gamma0-sp.I*gamma0*spatial)/h)/2
    electric = -gamma0*sum((e*g for e,g in zip(ecoef,gamma)), sp.zeros(4))
    magnetic = sp.I*sum((bcoef[i]*gamma[(i+1)%3]*gamma[(i+2)%3] for i in range(3)), sp.zeros(4))
    mixed = []
    for sign in (-1, 1):
        projection = (sp.eye(4)+sign*gamma0)/2
        for blade,coeff,spin in ((electric,ecoef,-sign),(magnetic,bcoef,sign)):
            value=sp.trace(projection*blade*pole*blade.H)
            assert sp.expand(value-(1+spin*w/h)*sum(v*v for v in coeff))==0
        mixed.append(sp.trace(projection*electric*pole*magnetic.H))
    assert sp.expand(mixed[0]-mixed[1])==0
    cross=sp.Matrix(momentum).cross(sp.Matrix(ecoef)).dot(sp.Matrix(bcoef))
    assert sp.simplify(mixed[0]-cross/h)==0
    b = sp.symbols("u1:4")
    a = 1+sum(b)
    squared_sines = sum(value*(2-value) for value in b)
    assert sp.expand(a*a-1-squared_sines-sum(b)**2-sum(value**2 for value in b))==0
    spherical = (1+3*sp.Rational(1,5))/8
    difference = spherical*sp.Rational(factorial(7),2**3*factorial(4))
    rate = 2*sp.Rational(factorial(4),2*factorial(3))
    assert (rate,difference,rate**2*difference/2,rate*difference/2)==(4,sp.Rational(21,4),42,sp.Rational(21,2))
    xi = sp.symbols("xi",real=True)
    mass_response = difference + xi*sp.Rational(2*factorial(3),factorial(4))
    assert sp.expand(rate*mass_response/2-xi-sp.Rational(21,2))==0

    photon, fermi, residual, v_squared, sin_squared = sp.symbols("photon fermi residual v_squared sin_squared")
    B = sin_squared*v_squared - residual**2
    # The two possible spin signs obey (1-x)(1+x)=|sin k|^2 / sinh(E_f)^2.
    det = photon**2*v_squared*B*sin_squared/fermi**2 - (photon*B/fermi)**2
    assert sp.simplify(det - photon**2*B*residual**2/fermi**2)==0
    s4 = sp.Rational(3,5)
    s4_squared = sp.Rational(3,9) + 6*sp.factorial2(3)**2/sp.factorial2(9)
    alpha = (1+s4)/4
    alpha2 = (1+2*s4+s4_squared)/16
    transverse = (sp.Rational(3,7)-s4_squared)/2
    moments = [sp.Rational(factorial(3+p),factorial(3)*2**p) for p in (2,4)]
    mixed = moments[0]*alpha/4
    smaller = moments[1]*(alpha2/16+transverse/64)
    assert (mixed,smaller,smaller-mixed**2)==(sp.Rational(1,2),sp.Rational(35,64),sp.Rational(19,64))
    gram = sp.Matrix([[1,mixed],[mixed,smaller]])
    loss = sp.Matrix([[4,6*mixed],[6*mixed,8*smaller]])
    t = sp.symbols("t")
    assert sp.simplify((loss-t*gram).det()/gram.det()-((t-6)**2-sp.Rational(140,19)))==0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check()
    print("Arbitrary-polarization spin traces, Ward constants, plane eigenvalue and one-step slopes passed.")
