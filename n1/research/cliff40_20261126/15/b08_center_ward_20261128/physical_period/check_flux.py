"""Exact spin trace and periodic autocorrelation check of the translated flux construction."""
from fractions import Fraction as F
import sympy as sp

pauli=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
time=sp.diag(1,1,-1,-1)
space=[sp.zeros(2).row_join(sp.I*s).col_join((-sp.I*s).row_join(sp.zeros(2))) for s in pauli]
B=space[0]*space[1]
E=time*space[2]
plus=(sp.eye(4)+time)/2
minus=(sp.eye(4)-time)/2


def check(n,m,sign):
    t=n//3
    e={0:1,2:-1,t-3:sign,t-1:-sign}
    def corr(u):
        return F(sum(x*e.get((s+u)%n,0) for s,x in e.items()),n)
    assert (corr(t-1),corr(t),corr(t+1))==(-F(sign,n),0,0)
    a=1+m
    def thermal(u):
        return a**(n-u-1)/(1+a**n),-a**(u-1)/(1+a**n)
    def projected(sink,source,u,proj):
        g,h=thermal(u)
        return -(proj*sink*(g*plus+h*minus)*source).trace()
    c=[];tau=[];s=[]
    # The calculation is homogeneous in b² and sin²(epsilon); both are set to one here.
    for proj in (sp.eye(4),time):
        c.append(projected(B,B,t,proj)+corr(t)*projected(E,E,t,proj))
        tau.append(sum(F(shift,2)*corr(t+shift)*projected(space[2],E,t+shift,proj) for shift in (-1,1)))
        s.append(sum(F(shift,2)*(projected(B*time,B,t+shift,proj)
                    +corr(t+shift)*projected(E*time,E,t+shift,proj)) for shift in (-1,1)))
        for sink,source in ((B,E),(E,B),(B*time,E),(E*time,B),(space[2],B)):
            for projector in (plus,minus):
                assert (proj*sink*projector*source).trace()==0
    den=c[0]*tau[1]-c[1]*tau[0]
    num=s[1]*tau[0]-s[0]*tau[1]
    u,v=thermal(t);x,y=thermal(t-1)
    assert den==F(4*sign,n)*(u*x+v*y)
    assert num==(a-1/a)*den/2 and den*sign>0


if __name__=='__main__':
    for n in (36,39,42,48):
        for m in (F(-1,2592),F(0),F(1,2592)):
            for sign in (-1,1):check(n,m,sign)
    print('24 exact translated-orbit numerator and denominator identities passed.')
