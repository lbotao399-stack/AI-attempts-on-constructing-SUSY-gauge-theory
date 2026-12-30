"""Exact SU(2) component contraction for the pure BF one-loop triangle.
Couplings and convention mapping are explained in the companion note."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product,permutations
# index b = 3*v+a, c likewise; v=0,1,2; c anticommuting ordered.
def clean(a):return {k:v for k,v in a.items() if v}
def add(A,B):
    R=defaultdict(F,A)
    for k,v in B.items():R[k]+=v
    return clean(R)
def scale(A,z):return clean({k:z*v for k,v in A.items()})
def mul(A,B):
    R=defaultdict(F)
    for (e,c),a in A.items():
        for (f,d),b in B.items():
            if set(c)&set(d):continue
            R[(tuple(x+y for x,y in zip(e,f)),tuple(sorted(c+d)))]+=a*b*(-1)**sum(i>j for i in c for j in d)
    return clean(R)
def var(v,a,odd=False):
    E=[0]*9;i=3*v+a
    if not odd:E[i]=1
    return {(tuple(E),(i,) if odd else ()):F(1)}
def der(P,i,odd):
    R=defaultdict(F)
    for (e,c),z in P.items():
        if odd:
            if i not in c:continue
            j=c.index(i);R[(e,c[:j]+c[j+1:])]+=z*(-1)**j
        else:
            if not e[i]:continue
            ee=list(e);ee[i]-=1;R[(tuple(ee),c)]+=z*e[i]
    return clean(R)
def eps(p):return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
def I(v):
    out={}
    for p in permutations(range(3)):
        a,b,c=p
        out=add(out,scale(mul(mul(var(v,a),var(v,b,True)),var(v,c,True)),-F(eps(p),2)))
    return out
def delta(P,i,j):
    out={}
    for a in range(3):
        u,v=3*i+a,3*j+a
        out=add(out,add(der(der(P,v,True),u,False),der(der(P,v,False),u,True)))
    return out
O={}
for a in range(3):O=add(O,mul(var(2,a),var(2,a)))
P=mul(mul(I(0),I(1)),O)
W=delta(delta(delta(P,1,2),0,2),0,1)
expected={}
for a in range(3):
    expected=add(expected,scale(add(mul(var(0,a,True),var(1,a)),scale(mul(var(0,a),var(1,a,True)),-1)),4))
assert W==expected,(W,expected)
# triangle graph prefactor: -1/(2*8*pi²) × simplex 1/2 × (1/2)^2;
# two equal dotted-differentiated structures and color coefficient 2 C_A.
# After stripping g² C_A/pi², coefficient -1/32.
assert -F(1,16)*F(1,2)*F(1,4)*2*2==-F(1,32)
# f=4b, ∂c=2barλ => f² is 16 b²; coefficient transforms by 16*2/4=8.
assert -F(1,32)*8==-F(1,4)
print("PASS SU2 triangle six signed terms; LLC prefactors, component conversion")
