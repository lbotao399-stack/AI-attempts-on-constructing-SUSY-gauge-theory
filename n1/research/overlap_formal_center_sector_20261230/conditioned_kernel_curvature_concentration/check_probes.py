"""Exact finite checks for P1-P9. No gauge probabilities estimated by fixtures."""
from fractions import Fraction as Q
from itertools import combinations, product

import sympy as s

I2, J2 = s.eye(2), s.Matrix([[0,1],[-1,0]])
Jin = s.diag(J2, J2, J2)
Jout = s.diag(J2, J2)
eps = s.Rational(1,1000)


def axis(i,j,block):
    m = s.zeros(4,6)
    m[2*i:2*i+2, 2*j:2*j+2] = block
    assert Jout*m.conjugate() == m*Jin
    return m


def gram(cols):
    return sum((m.H*m for m in cols), s.zeros(6))


def detector():
    # Real independent columns need three different links here.
    a, b, c = (axis(0, i, q) for i,q in enumerate((I2,J2,-I2)))
    assert gram([a,b,c]) == s.eye(6)
    x,y,z = s.symbols("x y z",real=True)
    r = x*a+y*b+z*c
    assert s.simplify(r*r.H) == s.diag(x*x+y*y+z*z,x*x+y*y+z*z,0,0)
    # Two columns can have two right lines but just one output line.
    assert gram([a,b]) == s.diag(1,1,1,1,0,0)
    assert s.Matrix.hstack(*[m.reshape(24,1) for m in (a,b,c)]).rank()==3
    w = a+axis(1,1,I2)
    assert gram([w]) == gram([a,b]) and w.rank()==4
    # A bad triple only needs one small weight under P2.
    corners = [(1,1,eps),(1,eps,1),(eps,1,1)]
    for weights in corners:
        g = gram([coef*m for coef,m in zip(weights,(a,b,c),strict=True)])
        assert g.eigenvals() == {1:4,eps**2:2}
    return len(corners)


def interpolation():
    data = s.Matrix([[3,1,-2,4,0],[2,2,1,0,-3],[eps,-eps,eps,eps,eps]])
    rows = list(combinations(range(data.rows),2))
    cols = list(combinations(range(data.cols),2))
    d,I,K = max((abs(data.extract(i,k).det()),i,k)
                for i,k in product(rows,cols))
    assert d>0
    count=0
    for j in range(data.cols):
        pair = data.extract(I,K)
        v = pair.inv()*data.extract(I,[j])
        assert max(map(abs,v))<=1
        res = data[:,j]-data.extract(range(3),K)*v
        assert max(map(abs,res))<=3*eps
        for i in range(3):
            h = data.extract((*I,i),(*K,j))
            if len({*I,i})==3 and len({*K,j})==3:
                assert max(map(abs,h.adjugate()))<=d
            assert abs(h.det())==d*abs(res[i])
            assert h.adjugate()*h==s.eye(3)*h.det()
            count+=1
    return count


def compressed_score():
    # Spectral and spatial cuts can both fail to commute with the response.
    g = gram([axis(0,0,I2),axis(0,1,J2),axis(1,2,eps*J2)])
    site = s.kronecker_product(s.Matrix([[1,0,1],[0,0,0],[1,0,1]])/2,I2)
    assert site**2 == site and g*site!=site*g
    sections = [
        [s.eye(3)[:,j] for j in range(3)],
        [s.Matrix([3,0,4])/5, s.eye(3)[:,1]],
        [s.Matrix([3,0,4])/5],
        []]
    old = s.eye(6)
    for i,sec in enumerate(sections):
        ps = [s.kronecker_product(v*v.T,I2) for v in sec]
        cut = sum(ps,s.zeros(6))
        assert cut**2==cut and cut*old==cut
        if i==1:
            assert cut*g != g*cut
        old = cut
        values = [(p*g).trace()/2 for p in ps]
        assert cut*g*cut == sum((x*p for x,p in zip(values,ps,strict=True)),s.zeros(6))
        act = sum((min(1,x*100)*p for x,p in zip(values,ps,strict=True)),s.zeros(6))
        active = (site*act).trace()/2
        rest = (site*(cut-act)).trace()/2
        assert active+rest == (site*cut).trace()/2
        assert 0<=active<=2+100*eps**2*site.rank()/2 and rest>=0
    return len(sections)


def powers():
    for h, b, rate in [(0,5,Q(1,3)),(1,3,Q(1,4))]:
        d = Q((h+2)*b,2)-4
        assert rate == 2*d/(b+1) and 0<rate<1
        assert d-Q(b-1,2)*rate==rate
        assert 2*d/b>rate
        assert rate-Q(1,5)==[Q(2,15),Q(1,20)][h]
    return 2


print("P1-P9 quaternion weights, interpolation, compressed cuts, exponents",
      detector(),interpolation(),compressed_score(),powers())
