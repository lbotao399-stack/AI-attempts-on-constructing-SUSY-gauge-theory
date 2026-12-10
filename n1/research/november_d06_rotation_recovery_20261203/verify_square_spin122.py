"""Exact candidate spin-j plaquette overlaps, not physical thermal data."""
from fractions import Fraction as Q
from math import comb

def mul(p,q):
    u={}
    for i,x in p.items():
        for j,y in q.items(): u[i+j]=u.get(i+j,0)+x*y
    return u

sin2={0:Q(1,2),2:Q(-1,4),-2:Q(-1,4)}
sin4=mul(sin2,sin2)
sin6=mul(sin4,sin2)
cases=0
for j in range(1,30):
    m=2*j-2
    c={2*k-m:comb(k+2,2)*comb(m-k+2,2) for k in range(m+1)}
    g=mul(sin4,c)
    assert g[0]==Q(3,8)
    for d in range(j+2,40):
        assert Q(4,45)*(2*g[0]-g.get(2*d,0)-g.get(-2*d,0))==Q(1,15)
        cases+=1
    h=mul(c,c)
    normrad=2*sum(v*h.get(-k,0) for k,v in sin6.items())
    assert normrad==Q((m+1)*(m+2)*(m+4)*(m+5),64)
    assert Q(1,15)**2/(Q(4,45)*normrad)==Q(16,5*(2*j-1)*(2*j)*(2*j+2)*(2*j+3))
print(f'{cases} exact spin-j plaquette overlaps; 29 Gegenbauer norms and normalized squared lower bounds.')
