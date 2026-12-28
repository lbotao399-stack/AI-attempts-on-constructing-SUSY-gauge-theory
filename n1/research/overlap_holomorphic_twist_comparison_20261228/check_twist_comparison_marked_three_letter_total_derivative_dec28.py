#!/usr/bin/env python3
"""Exact local derivative identities with bosonic b and single odd c last."""
from itertools import product
from collections import defaultdict
D=range(2);C=range(3)
def e(a,b):return 1 if (a,b)==(0,1) else -1 if (a,b)==(1,0) else 0
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    t=(a,b,c)
    return (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))
def jt(*inds):return tuple(sorted(inds))
def mono(A,ja,B,jb,C,jc):return tuple(sorted([(A,jt(*ja)),(B,jt(*jb))]))+( (C,jt(*jc)), )
def add(P,m,v):P[m]+=v
def clean(P):return {m:v for m,v in P.items() if v}
def deriv(P,d):
    Q=defaultdict(int)
    for m,z in P.items():
        for i in range(3):
            x=list(m);color,jet=x[i];x[i]=(color,jt(*jet,d))
            y=tuple(sorted(x[:2]))+(x[2],)
            Q[y]+=z
    return Q
T1=defaultdict(int);T2=defaultdict(int);V1=[defaultdict(int) for _ in D];V2=[defaultdict(int) for _ in D]
for A,B,Cc in product(C,repeat=3):
    f=eps(A,B,Cc)
    for a,b,c,d in product(D,repeat=4):
        add(T1,mono(A,(a,),B,(b,c),Cc,(d,)),f*e(a,b)*e(c,d))
        # raising both indices of c derivative against lower b derivatives a,b
        add(T2,mono(A,(),B,(a,b),Cc,(c,d)),f*e(a,c)*e(b,d))
    for a,b,d,k in product(D,repeat=4):
        # V1^d = epsilon (∂a b_A)(∂b b_B) epsilon^{ab} ∂^d c_C
        add(V1[d],mono(A,(a,),B,(b,),Cc,(k,)),f*e(a,b)*e(d,k))
        # V2^d = epsilon b_A(∂a b_B) ∂^d ∂^a c_C
        add(V2[d],mono(A,(),B,(a,),Cc,(b,k)),f*e(d,b)*e(a,k))
R1=defaultdict(int);R2=defaultdict(int)
for d in D:
    for m,v in deriv(V1[d],d).items():R1[m]+=v
    for m,v in deriv(V2[d],d).items():R2[m]+=v
assert clean(R1)=={m:2*v for m,v in clean(T1).items()}
assert clean(R2)==clean(T2)
M1=mono(0,(0,),1,(1,1),2,(0,))
M2=mono(0,(),1,(1,1),2,(0,0))
assert (T1[M1],T2[M1],T1[M2],T2[M2])==(-1,0,0,1)
print("PASS exact local derivative 2 T1",len(clean(T1)),"components; derivative T2",len(clean(T2)),"components; independent M1/M2 present")
