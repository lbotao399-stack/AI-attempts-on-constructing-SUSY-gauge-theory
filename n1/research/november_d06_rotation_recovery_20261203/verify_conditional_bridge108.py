"""Exact finite tests of the R108 conditional flag/log and pivot-sector inequalities.
Finite toy disintegrations, not a simulation of a Wilson sea or a proof of H3.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

k=4
q=F(1,32768)  # cube root 1/32
u=F(32,k); b=F(1,32)
Y={}; unk=None; masks=list(product(range(2),repeat=k))
for c in masks:
    h=prod(q if i else 1-q for i in c)
    for y in (c,unk):
        # reveal or forget the entire pattern; correlated exterior and nontrivial negative sea.
        p=-1 if all(c) and y is not None else 1
        a=F((-1)**(sum(c)+int(y is None)),32)
        # n(s)=p+a s+c2 s² gives ||n-p|| <= 3/64.
        c2=F((-1)**int(c[0]),64)
        Y.setdefault(y,[]).append((h/2,c,p,a,c2))
ep=sum(w*p for rows in Y.values() for w,_,p,*_ in rows)
m0=1/ep
for S in masks:
    val=sum(w for rows in Y.values() for w,c,*_ in rows if all(x<=i for x,i in zip(S,c)))
    assert val==q**sum(S)
totD=badweight=F(0); tested=0
def mul(a,b):
    o={}
    for (i,t),v in a.items():
        for (j,s),w in b.items():
            ij=tuple(l+r for l,r in zip(i,j))
            if t+s+sum(ij)>4: continue
            key=(ij,t+s);o[key]=o.get(key,0)+v*w
    return {k:v for k,v in o.items() if v}
for rows in Y.values():
    wY=sum(w for w,*_ in rows)
    den=sum(w*p for w,_,p,*_ in rows)/wY
    joint={}; D=0
    for S in masks:
        ss=[r for r in rows if all(x<=i for x,i in zip(S,r[1]))]
        if any(S):D+=u**sum(S)*sum(r[0] for r in ss)/wY
        for j in range(3):
            if den:
                joint[S,j]=sum(r[0]*r[j+2] for r in ss)/wY/den
    totD+=wY*D
    if D>b:badweight+=wY
    if 1-den>F(1,8) or D>b: continue
    z=(0,)*k
    joint[z,0]-=1
    delta=sum(abs(v)*u**sum(S) for (S,j),v in joint.items())
    assert delta<=F(25,112)
    power={(z,0):F(1)}
    L={}
    for i in range(1,5):
        power=mul(power,joint)
        for key,val in power.items(): L[key]=L.get(key,0)+F((-1)**(i+1),i)*val
    flag=sum(abs(v)*u**sum(S) for (S,j),v in L.items() if any(S))
    assert flag<=2*D
    tested+=1
assert totD==(1+q*u)**k-1 and badweight*b<=totD and 1<=tested<17

# Independent, nonuniform binary pivot kernels given a hidden common fine field.
# Discrete group Z/2 translations/inverse play the role of Haar translations.
l=F(1,16); sp=F(1,2**30); cases=0
for y in [0,1]:
  for C in masks:
    m=bias=nerr=F(0)
    for U in [0,1]:
      for g in masks:
        if tuple(v^U^y for v in g)!=C: continue
        weight=F(1,2)*prod((l if v^U^(j%2) else 1-l) for j,v in enumerate(g))
        bad=sp if U else 0
        m+=weight;bias+=bad*weight
        nerr+=weight*F((-1)**sum(g),10)
    assert m>=l**k and bias<=sp and sp<=l**k/8
    assert m-bias>=F(7,8)*m and abs(nerr)/(m-bias)<=F(8,7)*F(1,10)
    cases+=1
print(f"{len(Y)} exterior fibers, {len(masks)} exact subset masses, {tested} good fibers with joint log jets through degree 4; {cases} own-sector normalization/mark checks; rare fiber signed vacuum = -1; all exact.")
