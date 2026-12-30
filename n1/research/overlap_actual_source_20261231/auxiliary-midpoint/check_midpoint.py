#!/usr/bin/env python3
"""Independent exact Gaussian-rational checks of the actual finite CAR,
two distinct cross-Grams, graded word binding and corrected layers.
These are finite diagnostics, NOT an RG estimate or physical Haar proof."""
from itertools import product
from functools import lru_cache
from random import Random
from sympy import Matrix, eye, zeros, I, conjugate, expand, Rational

rng=Random(2098)
def clean(M): return M.applyfunc(expand)
def adj(M): return M.conjugate().T
def eq(M,N): return clean(M-N)==zeros(M.rows,M.cols)
def gc(): return rng.randint(-2,2)+I*rng.randint(-2,2)
def randM(n): return Matrix(n,n,lambda a,b:gc())
def rvec(q): return [gc() for _ in range(q)]
@lru_cache(None)
def fock(q):
    states=list(product((0,1),repeat=q))
    n=len(states)
    K=Matrix.diag(*[(-1)**sum(t) for t in states])
    acts={}
    for p,i in product((False,True),range(q)):
        M=zeros(n)
        for r,t in enumerate(states):
            if t[i]==p:
                tc=t[:i]+(1-t[i],)+t[i+1:]
                M[r,states.index(tc)]=(-1)**sum(t[:i])
        acts[p,i]=M
    return states,K,acts
def emit(q,p,v):
    a=fock(q)[2]
    return sum(((v[i] if p else conjugate(v[i]))*a[p,i] for i in range(q)),zeros(2**q))
def many(q,H):
    a=fock(q)[2]
    return sum((H[i,j]*a[True,i]*a[False,j] for i,j in product(range(q),repeat=2)),zeros(2**q))
def both(P,R,X): return P*X*adj(R)
def first(q,p,i,X):
    _,K,a=fock(q)
    return -I*K*a[p,i]*X
def second(q,p,i,X):
    _,K,a=fock(q)
    return (-I if p else I)*K*X*a[p,i]
def gram(q,s,v,w): return Matrix(q,q,lambda i,j:sum(s[k]*v[k][i]*conjugate(w[k][j]) for k in range(len(s))))
def packed(q,H,G,s,v,w,wrong=False):
    V=gram(q,s,v,w)
    W=V if wrong else gram(q,s,w,v)
    return H.row_join(-V).col_join((-W).row_join(-G))
def quant(q,P,X):
    def side(k,p,i,M): return second(q,p,i,M) if k else first(q,p,i,M)
    return clean(sum((P[k*q+i,l*q+j]*side(k,True,i,side(l,False,j,X))
        for k,l,i,j in product(range(2),range(2),range(q),range(q))),zeros(2**q)))
def decomposed(q,H,G,s,v,w,X):
    res=many(q,H)*X+X*many(q,G)
    for p,k in product((False,True),range(len(s))): res+=s[k]*both(emit(q,p,v[k]),emit(q,p,w[k]),X)
    return clean(res)
# Strong one-slot exact -i/+i orientation discriminator.
s=[1];v=[[1]];w=[[I]]; H=G=zeros(1);X=eye(2)
assert gram(1,s,v,w)[0,0]==-I and gram(1,s,w,v)[0,0]==I
assert eq(quant(1,packed(1,H,G,s,v,w),X),decomposed(1,H,G,s,v,w,X))
assert not eq(quant(1,packed(1,H,G,s,v,w,True),X),decomposed(1,H,G,s,v,w,X))
assert not eq(packed(1,H,G,s,v,w,True),adj(packed(1,H,G,s,v,w,True)))
print("One-slot v=1,w=i: gramXY=-i, gramYX=+i; repeated XY removal mutation killed.")
def traceless(q):
    M=randM(q);H=M+adj(M)
    return clean(H-(H.trace()/q)*eye(q))
nchecks=0;badtrace=False;badcompleted=False
for q in [1,2,3]:
    states,K,a=fock(q)
    for p,i in product((False,True),range(q)):
        assert eq(adj(a[p,i]),a[not p,i])
        assert eq(K*a[p,i],-a[p,i]*K)
    assert eq(K*K,eye(2**q))
    for _ in range(5):
        H,G=traceless(q),traceless(q);s=[1,-1]
        v=[rvec(q),rvec(q)];w=[rvec(q),rvec(q)]
        X=randM(2**q); P=packed(q,H,G,s,v,w)
        assert eq(P,adj(P))
        assert eq(quant(q,P,X),decomposed(q,H,G,s,v,w,X))
        badtrace |= not eq(quant(q,packed(q,H,G+eye(q),s,v,w),X),decomposed(q,H,G+eye(q),s,v,w,X))
        A=many(q,H);B=many(q,G);r=Rational(1,3)
        channels=sum((s[k]*both(emit(q,p,v[k]),emit(q,p,w[k]),X)
                      for p,k in product((False,True),range(len(s)))),zeros(2**q))
        gen=A*X+X*adj(B)+channels
        corrected=X+r*gen+r*r*both(A,B,X)
        paired=both(eye(2**q)+r*A,eye(2**q)+r*B,X)+r*channels
        assert eq(corrected,paired)
        badcompleted |= not eq(X+r*gen,paired)
        nchecks+=1
assert badtrace and badcompleted
print(f"{nchecks} exact full actual Fock matrix decompositions / corrected layers (1–3 slots) PASS; nonzero trace and omitted quadratic drift correction mutations killed.")
# Verify written native upper action, word phase, and actual matrix parity.
nwords=0;badphase=False
for q in (1,2):
    states,K,a=fock(q);n=2**q
    for vgrade in (0,1):
        M=Matrix(n,n,lambda r,s:gc() if (sum(states[r])+sum(states[s]))%2==vgrade else 0)
        assert eq(K*M,(-1)**vgrade*M*K)
        slots=list(product((False,True),range(q)))
        for pword in [w for l in range(4) for w in product(slots,repeat=l)]:
            U=M;L=eye(n)
            for p,i in reversed(pword):
                U=second(q,not p,i,U)
                L=-I*K*a[p,i]*L
            phase=(-1)**(sum(p for p,_ in pword)+len(pword)*vgrade+len(pword)*(len(pword)-1)//2)
            assert eq(U,phase*M*adj(L))
            badphase |= not eq(U,M*adj(L))
            nwords+=1
assert badphase
q=1;a=fock(q)[2]
assert not eq(a[True,0]*a[False,0]+a[False,0]*a[True,0],zeros(2))
assert eq(a[True,0]*a[False,0]+a[False,0]*a[True,0],eye(2))
print(f"{nwords} exact ordered upper words on both actual grades PASS; omitted phase and repeated-slot contact-free mutations killed.")
# Finite corrected native unsigned layer. Actual endcaps differ by list index
# even when an underlying half-field repeats. Exact quadratic test of a
# low iteration, not the continuous exponential (Lean proves latter).
q=1;J=1;n=2
vs=[[1+I],[2-I],[1+I]]; Us=[randM(n) for _ in vs]; Ls=[randM(n) for _ in vs]
def finiteK(i,j):
    X=Us[i]*adj(Us[j])
    for _ in range(2):
        X=X+Rational(1,2)*sum((both(emit(q,p,vs[i]),emit(q,p,vs[j]),X) for p in (False,True)),zeros(n))
        X=clean(X)
    return expand(both(Ls[i],Ls[j],X)[0,0])
KM=Matrix(3,3,finiteK)
assert eq(KM,adj(KM))
bad_c=False
for _ in range(20):
    c=Matrix([gc() for _ in range(3)])
    z=expand((adj(c)*KM*c)[0])
    assert z.is_real and z>=0
    zw=expand((c.T*KM*c)[0])
    bad_c |= (zw.is_real is False) or (zw.is_real and zw<0)
assert bad_c
print("20 exact complex Gram quadratic forms on finite unsigned corrected layers PASS; missing conjugation mutation killed.")
