#!/usr/bin/env python3
"""Exact local Haar chart geometry and spectral-moment checks only."""
from fractions import Fraction as Q
from itertools import product, combinations
import json

O=(0,0,0)
axis=[(1,0,0),(0,1,0),(0,0,1)]
I=(1,0,0,0)
P=(0,1,0,0)
Z=(0,0,0,0)
dI=(0,Q(1,2),0,0)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)
def conj(a):
    return (a[0],-a[1],-a[2],-a[3])
def qmul(a,b):
    q,x,y,z=a;r,i,j,k=b
    return (q*r-x*i-y*j-z*k,q*i+x*r+y*k-z*j,
            q*j+y*r+z*i-x*k,q*k+z*r+x*j-y*i)
def seq(x,path):
    for k in path:
        j=abs(k)-1
        if k>0:
            yield (x,j),1
            x=add(x,axis[j])
        else:
            x=add(x,neg(axis[j]))
            yield (x,j),-1
def pval(path,links,gen=None):
    f=I; d=Z
    for e,orient in path:
        q=links.get(e,I)
        df=dI if e==gen else Z
        if orient<0:q,df=conj(q),conj(df)
        f,d=qmul(f,q),add(qmul(d,q),qmul(f,df))
    return f,d
def check_spatial_chart():
    targets=[(O,0),(neg(axis[0]),0)]
    exterior={}; unique=[]; support=set()
    for target in targets:
        x,i=target
        for j,sg in product([1,2],[-1,1]):
            # First link always forward, opposite always backward.
            p=list(seq(x,(i+1,sg*(j+1),-(i+1),-sg*(j+1))))
            assert p[0]==(target,1) and p[2][1]==-1
            assert sum(e in targets for e,o in p)==1
            support.update(e for e,o in p)
            oo=p[2][0]
            assert oo not in exterior
            exterior[oo]=P;unique.append((target,p))
    assert len(support)<=26 and len(unique)==8
    for t,p in unique:
        f,d=pval(p,exterior,t)
        assert f[0]==0 and d[0]==Q(1,2)
    assert 8*(Q(1,2)-2*Q(1,64))==Q(15,4)>3
    assert Q(15,4)-2>1
def check_magnetic_chart():
    leaves=[list(seq(O,p)) for p in ((1,2,-1,-2),(2,-1,-2,1),
            (-1,-2,1,2),(-2,1,2,-1))]
    support={e for L in leaves for e,o in L}
    unique=[e for e in support if sum(any(x==e for x,o in L) for L in leaves)==1]
    assert unique and len(support)<=16
    f=[pval(L,{unique[0]:P})[0] for L in leaves]
    assert sum(sum(v*v for v in q[1:]) for q in f)==1
    assert Q(1,2)-8*Q(1,64)>=Q(1,4)
def check_local_counts():
    # Any active spatial link has four spatial plaquettes, plus two
    # neighboring temporally ordered kernels. Independent exteriors cancel.
    for s in range(1,27):
        assert 2*(4+2)*s==12*s
    delta=Q(1,64)
    assert delta**3/Q(4)**3==Q(1,2**24)
    for b in (Q(4),Q(31,7),Q(64),Q(101)):
        for ell in range(80):
            nu=ell+1
            ratio_upper=2*(nu+1)/b+b/(2*(nu+2))
            assert max(ratio_upper,b/(2*(nu+1)))<=(1+b)*(ell+2)
            assert ell+2<=4*(1+Q(ell*(ell+2),4))
        H=1+3*(b*b+b)/4
        for q in (Q(-1),Q(0),Q(1),Q(-3,5),Q(7,8)):
            assert abs(1+3*b*q/4-(1-q*q)*b*b/4)<=H
    for n in range(5):
        assert (4**n)*(4**n)==16**n<=16**4
def check_normalization():
    charges=[Q(3,2),Q(5,7),Q(4,3),Q(3,5)]
    energies=[Q(1,7),Q(1,19),Q(1,12),Q(0)]
    def mom(j):return sum(a*x**j for a,x in zip(energies,charges))
    for u in range(1,30):
        assert mom(u)*mom(-1)**u>=mom(0)**(u+1)
    b=Q(64)
    g,e=Q(4,25),Q(3,19)
    B=g; E=-4*e/b**2
    assert -2*B*E==8*g*e/b**2
    assert -4*B*E==16*g*e/b**2

if __name__=='__main__':
    check_spatial_chart();check_magnetic_chart();check_local_counts();check_normalization()
    print(json.dumps({"aligned_electric_plaquettes":8,"complete_magnetic_leaves":4,
        "exact_local_geometry_and_operator_constants":True,"spectral_jensen_controls":29,
        "original_gauge_integral_numerically_evaluated":False,"finite_mass_sign_claim":False},
        sort_keys=True))
