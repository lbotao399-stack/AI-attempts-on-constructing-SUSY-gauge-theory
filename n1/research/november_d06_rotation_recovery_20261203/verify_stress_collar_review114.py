#!/usr/bin/env python3
"""Independent finite spin-ring analog for R114 collar identities. Not a gauge-theory test."""
from fractions import Fraction as Q
from itertools import product
import sympy as s

W=s.Matrix([[5,1],[1,5]])
U=s.Matrix([[1,1],[1,-1]])/s.sqrt(2)
lam=[s.Integer(6),s.Integer(4)]
vals=[-1,1]
def trace(x):return s.trace(x)
def eq(x,y):
    if isinstance(x,s.MatrixBase):
        assert (x-y).applyfunc(s.simplify)==s.zeros(*x.shape)
    else:
        assert s.simplify(x-y)==0,(x,y)
def pathop(M,d,mark):
    a=s.zeros(2)
    for h in product(range(2),repeat=d+1):
        z=mark(h)
        for k in range(d): z*=M[h[k],h[k+1]]
        a[h[0],h[-1]]+=z
    return a
def centered(M,N,d,A):
    mean=trace(M**(N-d)*A)/trace(M**N)
    return A-mean*M**d
def eigen(A):
    return (U.T*A*U).applyfunc(s.simplify)
def weights(A,N,d):
    B=eigen(A); Z=trace(W**N)
    return {(i,j): (B[i,j]**2*max(lam[i],lam[j])**(N-2*d)/Z/(2 if i==j else 1))
            for i in range(2) for j in range(i,2)}
def qij(i,j): return min(lam[i],lam[j])/max(lam[i],lam[j])
collar=parity=orth=tv=mask=0
for eps,mark0 in [(1,lambda i,j:vals[i]+vals[j]),
                  (1,lambda i,j:vals[i]*vals[j]),
                  (-1,lambda i,j:vals[i]-vals[j])]:
    for delta in [Q(0),Q(1,7),Q(1,10000)]:
        M=W+s.diag(s.Rational(delta),0) # separate positive proximate compressed Gibbs law
        # Interior = positions 0,1; exterior collar -1,2. Compute true canonical conditional.
        G={}
        for l,r in product(range(2),repeat=2):
            den=num=0
            for i,j in product(range(2),repeat=2):
                v=M[l,i]*M[i,j]*M[j,r]
                den+=v; num+=mark0(i,j)*v
            G[l,r]=num/den
        for l,r in G: eq(G[l,r],eps*G[r,l]); parity+=1
        for N,d in [(12,5),(16,7)]:
            # cuts symmetric about 1/2; pad the native short source, then use SAME width for g.
            L=(d-1)//2
            Q0=pathop(W,1,lambda h:mark0(h[0],h[1]))
            Qs=pathop(W,d,lambda h:mark0(h[L],h[L+1]))
            Qg=pathop(W,d,lambda h:G[h[L-1],h[L+2]])
            eq(Qs,W**L*Q0*W**L)
            eq(Qs.T,eps*Qs);eq(Qg.T,eps*Qg)
            # Exact conditional replacement in the compressed law at the level of its slab,
            # hence zero compressed separated residual. It need not be equal in original W.
            Ps=pathop(M,d,lambda h:mark0(h[L],h[L+1]))
            Pg=pathop(M,d,lambda h:G[h[L-1],h[L+2]])
            eq(Ps,Pg);orth+=1
            S=centered(W,N,d,Qs);H=centered(W,N,d,Qg)
            R=S-H
            eq(R.T,eps*R)
            wS=weights(S,N,d);wG=weights(H,N,d);wR=weights(R,N,d)
            Z=trace(W**N)
            for t in range(d,N-d+1):
                native=eps*trace(W**(N-t-d)*R*W**(t-d)*R)/Z
                pred=sum(w*(qij(i,j)**(t-d)+qij(i,j)**(N-t-d)) for (i,j),w in wR.items())
                eq(native,pred)
                assert native>=0
                collar+=1
            assert sum(wR.values())<=eps*trace(W**(N-2*d)*R*R)/Z
            err=sum(abs(wS[k]-wG[k]) for k in wS)
            assert err**2<=2*(sum(wS.values())+sum(wG.values()))*sum(wR.values());tv+=1
            w0=weights(centered(W,N,1,Q0),N,1)
            for (i,j) in wS:
                q=qij(i,j)
                eq(wS[i,j],q**(d-1)*w0[i,j])
                if q<1:
                    z=(1-q)**2/q
                    m=lambda n:q**(-n-1)*(1-q**N)*(1-q*q)/z
                    eq(m(d)*wS[i,j],m(1)*w0[i,j]); mask+=1
            if delta==0: eq(R,s.zeros(2))
print(f"PASS: {parity} conditional midpoint reflection checks, {orth} exact compressed residual cancellations, {collar} native separated parity-arc identities, {tv} squared TV bounds, {mask} DC padding invariances")
