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


def check_center_margins():
    # Write the forward and reflected images as functions of Q = q^t.
    q, Q, y, c = sp.symbols('q Q y c', positive=True)
    J, V = Q-Q**2, y*(Q+Q**2)
    Jp, Vp = q*Q-Q**2/q, y*(q*Q+Q**2/q)
    Jm, Vm = Q/q-q*Q**2, y*(Q/q+q*Q**2)
    R = (V*Vp+y**2*J*Jp)/(V*Vm+y**2*J*Jm)
    assert sp.factor(R-(q**2+Q**2)/(1+q**2*Q**2)) == 0
    multiplier = (1+c)*Q*(1+q**2)/(1+q**2*Q**2)
    thermal_y = 1/q-q
    for residual in (-(1+c)*(Vp-R*Vm)+multiplier*y**2*J,
                     (1+c)*(Jp-R*Jm)+multiplier*V):
        assert sp.factor(residual.subs(y, thermal_y)) == 0

    # cosh E increases with a since a^2>7/4. Its endpoints bracket q.
    def cosh_E(a):
        return (a+F(7, 4)/a)/2

    assert F(12, 5) < F(5, 2)-F(1, 2592) < F(5, 2)+F(1, 2592) < F(13, 5)
    assert F(5, 4) < cosh_E(F(12, 5)) < cosh_E(F(13, 5)) < F(17, 8)
    assert F(3, 64) > F(1, 2**8)
    assert F(1, 4) + F(1, 2)**24 < F(1, 2)  # R upper bound
    assert F(1, 2)+F(1, 2**8)+F(1, 2**15) < 1  # |b| bound
    assert (1-F(1, 2)**12)/24 > F(1, 32)  # J_t / q^t
    assert F(3, 2)/24 == F(1, 16)  # V_t / q^t is strictly larger
    assert F(2, 3)/64/16**2 > F(1, 2**16)  # x-slope of P
    assert 4*F(1, 64)*F(1, 32)*F(1, 16)*F(3, 2)**2 > F(1, 2**16)
    assert (F(1, 32)-F(32, 2**15))/8 > F(1, 2**10)  # perturbed T_1
    assert F(1, 32)/8 > F(1, 2**10)  # (S+T)_1
    assert 4*24**2 < 2**12  # one spin trace and two clover endpoints

    # Bounds for both summands in (5), valid for every N=3t>=36.
    assert F(240, 36**8) < F(1, 2**32)
    assert 36**11 < 2**57
    assert 36**16 <= 2**(4*36) and F(39, 36)**16 < 2**12
    assert 16*(2**12)**2 == 2**28
    assert 50 + 28 + 57 + 32 == 167 and 32 - 8 == 24
    assert 50 + 28 + 6 == 84 and 200 - 4 == 196
    assert F(1, 2**(24*12-167))+F(1, 2**(196*36-84-8*12)) < 1
    assert F(36, 2**12) < 1 and F(13, 24) < 1  # decay of 3t/2^t
    assert F(1, 2**35)-F(1, 2**50)-F(1, 2**38) > F(1, 2**37)
    assert F(1, 2**12)-F(1, 2**50)-F(1, 2**15) > F(1, 2**14)
    assert 4*2**14*F(1, 2**55) < F(1, 2**37)
    assert 32*36 < 2**(100*36) and F(39, 36) < 2**300


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_times()
    check_columns()
    check_center_margins()
    print('159 complete pulse autocorrelation triples, physical determinant Jacobian, '
          'thermal image multiplier and all-center margin bounds passed.')
