#!/usr/bin/env python3
"""Independent finite algebra checks for FU01; no gauge integral evaluated."""
from fractions import Fraction as Q
from itertools import product
import json

def za(a,b): return (a[0]+b[0],a[1]+b[1])
def zn(a): return (-a[0],-a[1])
def zm(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
Z=(0,0); O=(1,0); I=(0,1)
def neg(A): return [[zn(a) for a in row] for row in A]
def add(A,B): return [[za(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def mul(A,B):
    return [[sumz(zm(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def sumz(it):
    s=Z
    for a in it:s=za(s,a)
    return s
def eye(n):return [[O if i==j else Z for j in range(n)] for i in range(n)]
pauli=[[[Z,O],[O,Z]],[[Z,zn(I)],[I,Z]],[[O,Z],[Z,zn(O)]]]
g0=[[O if i==j and i<2 else zn(O) if i==j else Z for j in range(4)] for i in range(4)]
gamma=[g0]
for s in pauli:
    a=[[Z for j in range(4)] for i in range(4)]
    for i,j in product(range(2),repeat=2):
        a[i][j+2]=zm(I,s[i][j]);a[i+2][j]=zn(zm(I,s[i][j]))
    gamma.append(a)
assert mul(g0,g0)==eye(4)
for j in range(1,4):
    E=mul(g0,gamma[j])
    assert mul(E,g0)==neg(gamma[j])
    assert mul(g0,E)==gamma[j]
for i in range(1,4):
    for j in range(i+1,4):
        B=mul(gamma[i],gamma[j])
        assert mul(B,g0)==mul(g0,B)
for i,j in product(range(4),repeat=2):
    assert add(mul(gamma[i],gamma[j]),mul(gamma[j],gamma[i])) == ([[ (2,0) if a==b else Z for b in range(4)] for a in range(4)] if i==j else [[Z]*4 for _ in range(4)])

NV=6
def clean(d):return {k:v for k,v in d.items() if v}
def pvar(k):
    e=[0]*NV;e[k]=1;return {tuple(e):Q(1)}
def padd(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c.get(k,Q(0))+v
    return clean(c)
def pscale(a,c):return clean({k:v*c for k,v in a.items()})
def psub(a,b):return padd(a,pscale(b,-1))
def pmul(a,b):
    c={}
    for ka,va in a.items():
        for kb,vb in b.items():
            k=tuple(x+y for x,y in zip(ka,kb));c[k]=c.get(k,Q(0))+va*vb
    return clean(c)
def evaluate(a,values):
    ans=Q(0)
    for k,v in a.items():
        for n,x in zip(k,values):v*=x**n
        ans+=v
    return ans
ap,am,up,um,vp,vm=map(pvar,range(6))
c1=psub(ap,am);c2=padd(ap,am)
dc1=psub(um,up);dc2=pscale(padd(up,um),-1)
tau1=pscale(padd(vp,vm),-1);tau2=psub(vm,vp)
s1=psub(dc2,pscale(tau1,2));s2=psub(dc1,pscale(tau2,2))
p=psub(pmul(s2,tau1),pmul(s1,tau2))
delta=psub(pmul(c1,tau2),pmul(c2,tau1))
assert p==pscale(psub(pmul(up,vm),pmul(um,vp)),2)
assert delta==pscale(padd(pmul(ap,vm),pmul(am,vp)),2)
cases=0
for a,b,c,d in product([Q(1,3),Q(1),Q(5,2)],repeat=4):
    assert evaluate(p,[a,b,c,d,c,d])==0
    assert 2*c*d+(-2*d*c)==0
    assert evaluate(delta,[a,b,c,d,c,d])==2*(a*d+b*c)
    cases+=1
assert evaluate(delta,[Q(1)]*6)==4
assert evaluate(delta,[Q(1)]*6)!=-4
assert evaluate(p,[Q(1),Q(1),Q(2),Q(1),Q(1),Q(3)])==10
assert evaluate(p,[Q(1),Q(1),Q(2),Q(1),Q(1),Q(3)])!=5
def pc(c):return {} if not c else {(0,)*NV:Q(c)}
k,z,x,y=[pvar(j) for j in range(4)]
one=pc(1)
k2=pmul(k,k)
num=padd(k2,pmul(k,z))
den=padd(padd(k2,one),pscale(pmul(k,z),2))
# Exact numerators of the four rational optimization gaps.
assert psub(pmul(num,padd(k,one)),pmul(k,den))==pmul(pmul(k,psub(k,one)),psub(one,z))
assert psub(pmul(k,den),pmul(num,psub(k,one)))==pmul(pmul(k,padd(k,one)),padd(one,z))
assert padd(pmul(num,psub(one,k)),pmul(k,den))==pmul(pmul(k,padd(k,one)),padd(one,z))
assert psub(pmul(k,den),pmul(num,padd(k,one)))==pmul(pmul(k,psub(one,k)),psub(one,z))
R,r,h=Q(2),Q(1,4),Q(1,20)
J=R/(1+R)-r/(1+r);D=R/(1+R)-r/(1-r);K=R/(R-1)+r/(1-r)
assert 2*(J-(2*h+h*h)*K)==Q(91,200)
assert 2*(D-h*K)==Q(13,30)
# Mixed source ratios are not probabilities even for strictly positive Grams.
for A,B,C,want in [(Q(1),Q(5),Q(-2),Q(-1,2)),(Q(5),Q(1),Q(-2),Q(3,2))]:
    assert A*B>C*C
    assert (A+C)/(A+2*C+B)==want
# A pseudoinverse sandwich alone would drop a kernel/cross defect.
G=[[O,Z],[Z,Z]];defect=[[Z,O],[O,Z]]
assert mul(mul(G,defect),G)==[[Z,Z],[Z,Z]]
assert sumz(sumz(row) for row in defect)==(2,0)
# Positive source-only channel cancels as an exact polynomial.
assert psub(pmul(vp,vm),pmul(vm,vp))=={}
print(json.dumps({
 "status":"pass","arithmetic":"Gaussian integers and rational polynomials",
 "clifford_relations":16,"electric_source_plane_checks":3,
 "magnetic_source_plane_checks":3,"signed_readout_polynomial_identities":2,
 "electric_channel_cancellation_cases":cases,
 "wrong_delta_sign_rejected":True,"wrong_factor_two_rejected":True,
 "ratio_optimization_polynomial_identities":4,
 "conditional_p_coefficient":"91/200","conditional_delta_coefficient":"13/30",
 "mixed_ratio_probability_shortcut_rejected":True,
 "singular_range_shortcut_rejected":True,
 "physical_gauge_integrals_evaluated":0,"endpoint_signs_certified":0
},indent=2,sort_keys=True))
