"""Exact checks on the side-three thermal SU(2) example."""
from itertools import product
import sympy as sp


def run():
    extent = 3
    volume = extent**4
    identity = sp.eye(2)
    seam = sp.diag(sp.I, -sp.I)
    origin = (0, 0, 0, 0)
    points = tuple(product(range(extent), repeat=4))

    def jump(x, i):
        return tuple((a + (j == i)) % extent for j, a in enumerate(x))

    def link(x, i):
        if i == 0 and x[0] == extent - 1:
            return seam
        return -identity if (x, i) == (origin, 1) else identity

    action = 0
    rough = 0
    for x in points:
        for i in range(4):
            for j in range(i+1,4):
                face = link(x,i)*link(jump(x,i),j)*link(jump(x,j),i).H*link(x,j).H
                assert face in (identity,-identity)
                rough += int(face == -identity)
                action += 2*(2-sp.trace(face))
    assert (rough,action)==(6,48)
    periodic = (1, -sp.Rational(1,2), -sp.Rational(1,2))
    thermal = (sp.Rational(1,2), -1, sp.Rational(1,2))
    m = sp.Symbol('m', positive=True)

    def covariance(temporal):
        multiplicities = {}
        for phases in product(temporal,periodic,periodic,periodic):
            w = sum(1-c for c in phases)
            s = sum(1-c*c for c in phases)
            multiplicities[w,s] = multiplicities.get((w,s),0)+1
        residual = sum(count for (w,s),count in multiplicities.items() if (w,s)==(0,0))
        regular = sum(count*(m+w)/((m+w)**2+s) for (w,s),count in multiplicities.items() if (w,s)!=(0,0))
        return residual, (residual + m*regular)/volume

    nr,a = covariance(periodic)
    nt,b = covariance(thermal)
    assert 4*(2*nr+nt)==8
    x,y,t = sp.symbols('x y t')
    coeff=sp.diff((1+t*x)**4*(1+t*y)**2,t,4).subs(t,0).expand()
    assert coeff==24*(x**4+8*x**3*y+6*x**2*y**2)
    assert coeff.subs({x:a.subs(m,0),y:b.subs(m,0)})==sp.Rational(24,volume**4)
    print('Verified six central rough plaquettes, action 48, eight real-color/complex-spin zero coordinates, and residue 24/81^4.')


if __name__ == '__main__':
    run()
