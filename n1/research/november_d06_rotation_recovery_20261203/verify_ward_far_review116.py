#!/usr/bin/env python3
"""Independent exact WardFar audit: rational-complex finite padded traces, genuine two arcs,
spatial Fourier phases, signed tensor projection and static/conserved controls.

These are finite identities, not a simulation or proof of native Wilson measure estimates.
No dependencies other than the standard library.
"""
from fractions import Fraction as R
from itertools import product, permutations
from functools import lru_cache

zero = (R(0),R(0))
one = (R(1),R(0))
ii = (R(0),R(1))
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cj(a): return a[0],-a[1]
def sc(r,a): return r*a[0],r*a[1]
def absq(a): return a[0]**2+a[1]**2
def sm(seq):
    out=zero
    for a in seq: out=add(out,a)
    return out
def ipow(n): return ((R(1),R(0)),(R(0),R(1)),(R(-1),R(0)),(R(0),R(-1)))[n%4]
def adj(a): return tuple(tuple(cj(a[j][i]) for j in range(len(a))) for i in range(len(a)))
def matadd(a,b): return tuple(tuple(add(x,y) for x,y in zip(r,s)) for r,s in zip(a,b))
def matsc(r,a): return tuple(tuple(sc(r,x) for x in row) for row in a)
def matmul(a,b):
    return tuple(tuple(sm(mul(a[j][k],b[k][i]) for k in range(len(a))) for i in range(len(a))) for j in range(len(a)))

# Distinct and triply degenerate energies, with static same- and nonzero-momentum pairs.
la=(R(1),R(16,25),R(16,25),R(16,25),R(1,4))
n=len(la)
mom=((0,1,2),(2,3,0),(2,3,0),(1,0,1),(3,2,2))
N=40; L=4; t=10
Z=sum(l**N for l in la)
p=tuple(l**N/Z for l in la)
def xs(a,b,M):
    return tuple(tuple(sc(la[j]**a*la[i]**b,M[j][i]) for i in range(n)) for j in range(n))
def trace(M): return sm(M[k][k] for k in range(n))
def padded(M,s=0): return xs(L//2-s,L//2+s,M)
def f(seed):
    return tuple(tuple((R(((i+2)*(j+7)+seed*3)%13-6,7),
                        R(((i+5)*(j+3)+seed*5)%11-5,9)) for i in range(n)) for j in range(n))

sqchecks=extract=shiftchecks=0
for seed in range(6):
    M=f(seed)
    P=padded(M)
    direct=sc(1/Z,trace(matmul(xs(N-t-L,t-L,adj(P)),P)))
    rhs=sum(p[i]*(la[j]/la[i])**t*absq(M[j][i]) for i,j in product(range(n),repeat=2))
    assert direct==(rhs,R(0)); sqchecks+=1
    for q0 in (R(1,4),R(1,2),R(3,4),R(1)):
        choices=[(i,j) for i,j in product(range(n),repeat=2) if la[i]>=la[j]>=q0*la[i]]
        for mask in (choices, choices[::2], choices[1::2], []):
            v=sum(p[i]*absq(M[j][i]) for i,j in mask)
            assert v*q0**t<=rhs
            extract+=1
    for s in (-2,-1,0,1,2):
        P=padded(M,s)
        for j,i in product(range(n),repeat=2):
            d=sc(1/(la[j]**(L//2)*la[i]**(L//2)),P[j][i])
            assert d==sc((la[i]/la[j])**s,M[j][i])
            shiftchecks+=1

# The exact positive trace test is false without injectivity: retain a genuine algebra veto.
M=(((R(0),R(0)),(R(0),R(0))),((R(0),R(0)),(R(5),R(-2))))
assert absq(M[1][1])>0
# X=diag(1,0), reflected-square gaps both positive.
assert absq(M[0][0])==0

# Generic complex mixed two-arc decomposition, no Hermitian/parity assumption.
# For direct trace Tr(X^(N-t) B X^t A), the return terms are genuinely reversed.
arc_checks=tail_checks=0; mismatch=0
for seed in range(8):
    A=f(seed); B=f(seed+11)
    for tt in (4,7,10,19,20):
        direct=sc(1/Z,trace(matmul(xs(N-tt,tt,B),A)))
        terms=[]
        for i in range(n):
            terms.append(sc(p[i],mul(B[i][i],A[i][i])))
            for j in range(i+1,n):
                q=la[j]/la[i]
                terms.append(sc(p[i]*q**tt,mul(B[i][j],A[j][i])))
                terms.append(sc(p[i]*q**(N-tt),mul(B[j][i],A[i][j])))
        assert direct==sm(terms); arc_checks+=1
        t0=3
        for qH in (R(1,3),R(1,2),R(4,5),R(9,10)):
            mask=[(i,j) for i in range(n) for j in range(i+1,n) if la[j]/la[i]<qH]
            for backward in (False,True):
                clock=N-tt if backward else tt
                w=[p[i]*(la[j]/la[i])**t0 for i,j in mask]
                if backward:
                    ax=[A[i][j] for i,j in mask]; bx=[B[j][i] for i,j in mask]
                else:
                    ax=[A[j][i] for i,j in mask]; bx=[B[i][j] for i,j in mask]
                raw=sm(sc(p[i]*(la[j]/la[i])**clock,mul(a,b))
                       for (i,j),a,b in zip(mask,ax,bx))
                ua=sum(v*absq(a) for v,a in zip(w,ax))
                ub=sum(v*absq(b) for v,b in zip(w,bx))
                assert absq(raw)<=qH**(2*(clock-t0))*ua*ub
                tail_checks+=1
            # Reusing forward A norm for the backwards arc is not an identity.
            if sum(p[i]*(la[j]/la[i])**t0*absq(A[i][j]) for i,j in mask)!=sum(
                   p[i]*(la[j]/la[i])**t0*absq(A[j][i]) for i,j in mask):
                mismatch+=1
assert mismatch>0

# Spatial exact phases of a translation eigenspace (N_s=4^3=64), complex local tensor.
coords=tuple(product(range(4),repeat=3))
def diffmom(j,i): return tuple((mom[j][l]-mom[i][l])%4 for l in range(3))
def shift(M,z):
    return tuple(tuple(mul(ipow(sum(a*b for a,b in zip(diffmom(j,i),z))),M[j][i])
                       for i in range(n)) for j in range(n))
@lru_cache(None)
def mode(M, k):
    out=tuple(tuple(zero for _ in range(n)) for _ in range(n))
    for z in coords:
        omega=ipow(-sum(a*b for a,b in zip(k,z)))
        tm=tuple(tuple(sc(R(1,8),mul(omega,e)) for e in row) for row in shift(M,z))
        out=matadd(out,tm)
    return out
def spatial_deriv(M,l):
    ep=tuple(int(u==l) for u in range(3)); em=tuple(-a for a in ep)
    return matsc(R(1,2),matadd(shift(M,ep),matsc(-1,shift(M,em))))
def time_deriv(M):
    return tuple(tuple(sc((la[i]/la[j]-la[j]/la[i])/2,M[j][i]) for i in range(n)) for j in range(n))
sin=(R(0),R(1),R(0),R(-1))

phase_checks=ward_checks=account_checks=zero_static=spatial_static=0
# Clock index 0, transverse indices 1..3.
symmetric={(a,b):f(3+a+4*b) for a in range(4) for b in range(a,4)}
T=lambda a,b:symmetric[tuple(sorted((a,b)))]
for k in coords:
    # Verify actual Fourier source selection and sign, independent of source Ward algebra.
    modes=mode(T(0,1),k)
    for j,i in product(range(n),repeat=2):
        assert modes[j][i]==sc(8 if diffmom(j,i)==k else 0,T(0,1)[j][i])
        for l in range(3):
            assert mode(spatial_deriv(T(0,1),l),k)[j][i]==mul(sc(sin[k[l]],ii),modes[j][i])
            phase_checks+=1
    B={}
    for nu in range(4):
        BM=time_deriv(T(0,nu))
        for l in range(3): BM=matadd(BM,spatial_deriv(T(l+1,nu),l))
        B[nu]=mode(BM,k)
        for j,i in product(range(n),repeat=2):
            sig=(la[i]/la[j]-la[j]/la[i])/2
            expected=add(sc(sig,mode(T(0,nu),k)[j][i]),
                         sm(mul(sc(sin[k[l]],ii),mode(T(l+1,nu),k)[j][i]) for l in range(3)))
            assert B[nu][j][i]==expected
            ward_checks+=1
            if la[i]==la[j] and k==(0,0,0):
                assert expected==zero;zero_static+=1
            elif la[i]==la[j] and expected!=zero:
                spatial_static+=1
    for j,i in product(range(n),repeat=2):
        kk=R(2,3) # nonzero lattice sine fixture, exact real normalization
        sigma=(la[i]/la[j]-la[j]/la[i])/(2*kk)
        A=mode(T(0,0),k)[j][i]
        y=sm(mul(sc(sin[k[l]]/kk,ii),mode(T(l+1,0),k)[j][i]) for l in range(3))
        z=sm(sc(-sin[k[l]]*sin[k[m]]/kk**2,mode(T(l+1,m+1),k)[j][i])
             for l,m in product(range(3),repeat=2))
        b=sc(1/kk,B[0][j][i])
        d=sm(mul(sc(sin[k[l]]/kk**2,ii),B[l+1][j][i]) for l in range(3))
        assert b==add(sc(sigma,A),y) and d==add(sc(sigma,y),z)
        assert sigma**2*absq(A)-absq(y)==mul(b,cj(sub(sc(sigma,A),y)))[0]
        assert absq(z)-sigma**2*absq(y)==mul(d,cj(sub(z,sc(sigma,y))))[0]
        q=la[j]/la[i]; s=(1-q)**2/q
        assert s*(1+s/4)==(sigma*kk)**2
        account_checks+=1
assert zero_static>0 and spatial_static>0
A=(R(9,7),R(4,11)); sigma=R(3,5)
y=sc(-sigma,A); z=sc(sigma**2,A)
assert absq(A)>0 and add(sc(sigma,A),y)==zero and add(sc(sigma,y),z)==zero

# Four-dimensional B4 geometric tensor projection around half-cell midpoint.
# Components begin with asymmetric spatial dependence but are internally symmetric.
axes=range(4)
corners=tuple(product(range(2),repeat=4))
perms=tuple(permutations(axes)); signs=tuple(product((-1,1),repeat=4))
B4=tuple(product(perms,signs))
def transform(x,g):
    pi,e=g
    return tuple(x[pi[a]] if e[a]==1 else 1-x[pi[a]] for a in axes)
def inverse(g):
    pi,e=g
    inv=tuple(pi.index(a) for a in axes)
    return inv,tuple(e[inv[a]] for a in axes)
def raw_tensor(x,a,b):
    if a>b:a,b=b,a
    return ((1+a)*(3+b)*(1+sum((l+2)*v for l,v in enumerate(x)))+a*a+b*sum(x))%19-9
projected={}
for x in corners:
    for a,b in product(axes,repeat=2):
        projected[x,a,b]=R(sum(e[a]*e[b]*raw_tensor(transform(x,inverse((pi,e))),pi[a],pi[b])
                                  for pi,e in B4),len(B4))
projection_checks=0
for x in corners:
    for pi,e in B4:
        gx=transform(x,(pi,e))
        for a,b in product(axes,repeat=2):
            assert projected[gx,a,b]==e[a]*e[b]*projected[x,pi[a],pi[b]]
            assert projected[x,a,b]==projected[x,b,a]
            projection_checks+=1

print(f"reflected-square={sqchecks}; mask extraction={extract}; shift undressing={shiftchecks}; 1 injectivity veto")
print(f"literal mixed two-arc traces={arc_checks}; forward/return high-gap inequalities={tail_checks}; unequal orientation norms={mismatch}")
print(f"exact spatial phases={phase_checks}; Ward entries={ward_checks}; both accounts/pole identity={account_checks}; static zero={zero_static}; nonzero static spatial={spatial_static}; 1 conserved witness")
print(f"signed-permutation tensor projection={projection_checks}")
