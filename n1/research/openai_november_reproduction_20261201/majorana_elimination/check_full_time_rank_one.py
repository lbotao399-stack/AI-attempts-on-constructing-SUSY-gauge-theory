"""Check the full clock autocorrelations and the transverse physical determinant zero."""
from fractions import Fraction as F
import sympy as sp


def check_times():
    for n in range(36,195,3):
        t = n//3
        for b,c in ((F(-3,11),F(2,13)), (F(3,10),F(-1,17)), (F(0),F(1,2))):
            v = [F(0)]*n
            v[0],v[t-2],v[t],v[t+2] = 1,b,c,1
            leaves = [(v[j]+v[j-1])/2 for j in range(n)]
            lags = [sum(leaves[i]*leaves[(i+lag)%n] for i in range(n))/n
                    for lag in (t-1,t,t+1)]
            assert lags == [(b+c)/(4*n), 2*c/(4*n), (1+c)/(4*n)]


def check_columns():
    J,V,Jp,Jm,Vp,Vm,d,y,b,c = sp.symbols('J V Jp Jm Vp Vm d y b c')
    det = lambda u,v: sp.det(sp.Matrix.hstack(u, v))
    mass = 2*sp.Matrix([d*J*(1+2*c),V*(1-2*c)])
    current = sp.Matrix([-y*y*J,-d*V])
    mixing = sp.Matrix([-(1+c)*Vp+(b+c)*Vm,d*((1+c)*Jp-(b+c)*Jm)])
    p, delta = det(mixing,current), det(mass,mixing)
    h = det(mass,current)
    expected = d*((1+c)*(V*Vp+y*y*J*Jp)-(b+c)*(V*Vm+y*y*J*Jm))
    assert sp.expand(p-expected) == 0
    assert sp.expand(h-2*J*V*(y*y-d*d-2*c*(y*y+d*d))) == 0
    root_c = (y*y-d*d)/(2*(y*y+d*d))
    root_b = (1+root_c)*(V*Vp+y*y*J*Jp)/(V*Vm+y*y*J*Jm)-root_c
    zero = {b:root_b,c:root_c}
    assert all(sp.factor(x.subs(zero))==0 for x in (p,h,delta))
    k = (mixing[0]/current[0]).subs(zero)
    jj = (mass[0]/current[0]).subs(zero)
    assert sp.factor(k) != 0
    for v in (b,c):
        assert sp.factor((delta.diff(v)-k*h.diff(v)+jj*p.diff(v)).subs(zero))==0
    forward,backward,q = sp.symbols('forward backward q', nonzero=True)
    thermal = {Jp:forward*q-backward/q, Vm:forward/q+backward*q,
               Jm:forward/q-backward*q, Vp:forward*q+backward/q}
    assert sp.expand((Jp*Vm-Jm*Vp).subs(thermal)-2*forward*backward*(q*q-q**-2))==0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_times()
    check_columns()
    print('159 complete pulse autocorrelation triples and symbolic physical determinant Jacobian passed.')
