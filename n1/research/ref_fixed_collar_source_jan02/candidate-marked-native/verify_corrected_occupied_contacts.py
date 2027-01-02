"""Exact dyadic CAR check on a complex rotated occupied bank.
No normalization by the reference overlap. Tests transformed raw letters,
all ordered triples (repeats included), and actual ordered board monomials.
"""
import numpy as np
from itertools import product,combinations
n=4; dim=1<<n
I=np.eye(n,dtype=complex); Iw=np.eye(dim,dtype=complex)
def matput(j):
    M=np.zeros((dim,dim),complex)
    for s in range(dim):
        if not s>>j&1:
            M[s|(1<<j),s]=(-1)**((s&((1<<j)-1)).bit_count())
    return M
put=[matput(j) for j in range(n)]
take=[p.T for p in put]
def c(v):return sum((v[j]*put[j] for j in range(n)),np.zeros_like(Iw))
def d(v):return sum((v[j]*take[j] for j in range(n)),np.zeros_like(Iw))
def anti(A,B):return A@B+B@A
def quant(A):
    # exact determinant formula by permutation, not LU floating division
    from itertools import permutations
    def det(B):
        r=len(B)
        return sum((-1)**sum(p[i]>p[j] for i in range(r) for j in range(i+1,r))*np.prod([B[i,p[i]] for i in range(r)]) for p in permutations(range(r)))
    M=np.zeros((dim,dim),complex)
    for x,y in product(range(dim),repeat=2):
        a=[j for j in range(n) if x>>j&1];b=[j for j in range(n) if y>>j&1]
        if len(a)==len(b):M[x,y]=det(A[np.ix_(a,b)])
    return M
check=0
def eq(A,B):
    global check
    assert np.array_equal(A,B),np.max(np.abs(A-B));check+=1
# dyadic complex one-body basis U, occupied first 2.
U=np.diag([1,1j,-1,-1j])@np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],complex)/2
P=U@np.diag([1,1,0,0])@U.conj().T
J0=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]],complex)
J=U@J0@U.T
# general F offdiagonal cap, complex dyadics
F=np.array([[0,1,0,1j],[2,0,1,-1],[0,2,0,1],[-1j,0,2,0]],complex)/4
T=(I-P)@F@P; A=I+T; Ai=I-T
eq(T@T,np.zeros_like(T));eq(A@Ai,I);eq(A@P@Ai,P+T)
p=quant(U)[:,3]; Q=quant(A)
# literal row source columns are the conjugate of a unitary column.
v=[U.conj()[:,i] for i in range(n)]
raw=[d(x)+c(J.T@x) for x in v]
bareE=[d(P.T@x)+c((I-P)@J.T@x) for x in v]
kill=[d((I-P).T@x)+c(P@J.T@x) for x in v]
E=[bareE[i]+d(T.T@x)-c(T@J.T@x) for i,x in enumerate(v)]
B0=(I-P)@J.T+J@P.T
B=B0-T@J.T+(T@J.T).T
D=[c((I-P)[:,j]) if tag else d(P.T[:,j]) for tag,j in product([False,True],range(n))]
cross=np.zeros((n,len(D)),complex); bj=np.zeros((n,n),complex)
for i,x in enumerate(v):
    eq(raw[i]@Q,Q@(E[i]+kill[i]));eq(kill[i]@p,np.zeros_like(p))
    for j,y in enumerate(v):
        bj[i,j]=x.T@B@y
        eq(anti(kill[i],E[j]),bj[i,j]*Iw)
        eq(anti(E[i],E[j]),np.zeros_like(Iw))
        eq(anti(kill[i],kill[j]),np.zeros_like(Iw))
    for k,(tag,j) in enumerate(product([False,True],range(n))):
        cross[i,k]=(x.T@(I-P)[:,j]) if tag else (P@J.T@x)[j]
        eq(anti(kill[i],D[k]),cross[i,k]*Iw)
        eq(anti(E[i],D[k]),np.zeros_like(Iw))
        eq(D[k]@Q,Q@D[k])
def evalword(w):
    z=p
    for k in reversed(w):z=D[k]@z
    return z
def deriv(i,G):
    H={}
    for w,q in G.items():
        for k,a in enumerate(w):
            t=w[:k]+w[k+1:]
            H[t]=H.get(t,0)+(-1)**k*q*cross[i,a]
    return H
def evalpol(G):return sum((q*evalword(w) for w,q in G.items()),np.zeros_like(p))
boards=[{w:1} for q in range(4) for w in combinations(range(len(D)),q)]
boards.append({(0,2):1,(1,3,5):1j,(4,7):-1/4,():3/4})
for i,j,k in product(range(n),repeat=3):
    for G in boards:
        g=evalpol(G);Di=deriv(i,G);Dj=deriv(j,G);Dk=deriv(k,G)
        ei,ej,ek=E[i],E[j],E[k]
        rhs=(ei@ej@ek@g + ei@ej@evalpol(Dk) - ei@ek@evalpol(Dj) + ej@ek@evalpol(Di)
             +ei@evalpol(deriv(j,Dk))-ej@evalpol(deriv(i,Dk))+ek@evalpol(deriv(i,Dj))
             +evalpol(deriv(i,deriv(j,Dk)))
             +bj[i,j]*(ek@g+evalpol(Dk))-bj[i,k]*(ej@g+evalpol(Dj))+bj[j,k]*(ei@g+evalpol(Di)))
        eq(raw[i]@raw[j]@raw[k]@Q@g,Q@rhs)
print('PASS',check,'dyadic complex exact CAR/contact identities; ordered triples',n**3,'board polynomials',len(boards))
# Exact even board exponential identities in the tag exterior algebra.
def add(*args):
    z={}
    for G in args:
        for w,v in G.items():z[w]=z.get(w,0)+v
    return {w:v for w,v in z.items() if v}
def scale(G,s):return {w:s*v for w,v in G.items() if s*v}
def mul(G,H):
    z={}
    for w,v in G.items():
        for u,t in H.items():
            if set(w)&set(u):continue
            k=tuple(sorted(w+u));sg=(-1)**sum(a>b for a in w for b in u)
            z[k]=z.get(k,0)+sg*v*t
    return {w:v for w,v in z.items() if v}
H={(0,2):1/2,(1,3):1j/4,(4,6):-1/4,(5,7):1/8,(0,2,5,7):1j/2}
G={():1}
# Each nonconstant even monomial is square-zero; they commute exactly.
# Thus exp(H)=product(1+monomial), no non-dyadic factorial divisions.
for w,q in H.items():
    assert mul({w:q},{w:q})=={}
    G=mul(G,{():1,w:q})
for i,j,k in product(range(n),repeat=3):
    hi,hj,hk=(deriv(r,H) for r in (i,j,k))
    fij=deriv(i,hj);fik=deriv(i,hk);fjk=deriv(j,hk)
    assert add(deriv(i,G),scale(mul(hi,G),-1))=={};check+=1
    assert add(deriv(i,deriv(j,G)),scale(mul(add(fij,mul(hi,hj)),G),-1))=={};check+=1
    formula=add(deriv(i,fjk),mul(fij,hk),scale(mul(fik,hj),-1),mul(fjk,hi),mul(mul(hi,hj),hk))
    assert add(deriv(i,deriv(j,deriv(k,G))),scale(mul(formula,G),-1))=={};check+=1
print('PASS 192 even-board exponential derivative identities; total',check)
