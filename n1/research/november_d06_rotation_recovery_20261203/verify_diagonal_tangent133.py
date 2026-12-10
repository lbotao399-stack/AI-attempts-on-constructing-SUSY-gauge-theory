#!/usr/bin/env python3
"""Exact source-algebra checks for R133. Not an interaction or low-spectrum numerical simulation."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
from pathlib import Path
from random import Random
import hashlib
import sympy as sp
here=Path(__file__).resolve().parent
root=here.parent
repo=here.parents[2]
pins={
 'r114_research/electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
 'r115_research/electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
 'r115_research/trace_dtn_row115.md':'0e5afed52383c7bb131400646c97d3fc6a538cfc',
 'r116_research/fermion_stress116.md':'9e596893d82c9b2b042393efe0a6ad689a0c2fde',
 'r117_research/flip117.md':'2f262908c32852321d5754cd941755124641bc73',
 'r117_research/gauge_complete117.md':'2a6604dd1f7e613df28337978b9809bd6a825990',
 'r111_research/native_stress_candidate111.md':'4bdf72ddcc85b10cab6873270fa63bec573754a5',
 'r111_research/spectral_stress_candidate.md':'9860c490d9bef8ee1f227e0c0df65e2b463c5a9b',
 'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'r132_research/ward_fermion_eom132.md':'829eaf3e9dd3629da6cfef3c6ae469119d49ba9a',
 'r132_leads/historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998',
 'r132_leads/replay_repo/n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'r132_leads/replay_repo/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5'
}
def gitblob(a):return hashlib.sha1(b'blob '+str(len(a)).encode()+b'\x00'+a).hexdigest()
for p,h in pins.items():
    name=Path(p).name
    candidates=[here/name,root/p]
    if 'n1/research/' in p:
        native=p[p.index('n1/research/'):]
        candidates.extend([repo/native,repo.parent/'historical'/native, root/'r133_leads/replay_repo'/native])
    assert any(c.is_file() and gitblob(c.read_bytes())==h for c in candidates),(p,h)
rng=Random(133012)
checks={}
def counted(name):
    checks[name]=checks.get(name,0)+1
def R(a):return sp.Rational(a.numerator,a.denominator) if isinstance(a,F) else sp.Rational(a)
def matrand(n):
    return sp.Matrix(n,n,lambda i,j: R(rng.randrange(-6,7))/7)
def sym(n):
    M=matrand(n);return M+M.T
def eq(x,y,name):
    assert x==y,(name,x,y)
    counted(name)

# Actual endpoint/clock placement coefficients for arbitrary spatial profiles:
# outgoing and incoming correspond physically to one repeated-face trace each,
# temporal average acts on site-centered marks and Haar term is cut-centered.
for N in (4,6,8):
    sites=list(product(range(N),repeat=3))
    f={x:F(rng.randrange(-7,8),5) for x in sites}
    def shift(x,i,n):
        z=list(x);z[i]=(z[i]+n)%N;return tuple(z)
    gauge=defaultdict(F); haar=defaultdict(F)
    for x in sites:
        for i in range(3):
            for e in ((x,i),(shift(x,i,-1),i)):
                gauge[e]+=F(3,32)*f[x] # original 3/16 repeated term times diagonal half
                haar[e]-=F(3,8)*f[x] # Haar original -3/16 TrP = -3/8 t
    for x in sites:
        for i in range(3):
            e=(x,i);barf=(f[x]+f[shift(x,i,1)])/2
            eq(gauge[e],F(3,16)*barf,'actual_endpoint')
            eq(haar[e],-F(3,4)*barf,'actual_haar')

# Native repeated-face Haar differential exact on rational unit quaternions.
for _ in range(100):
    x=[F(rng.randrange(-8,9),9) for _ in range(3)]
    s=sum(t*t for t in x);u=((1-s)/(1+s),*(2*t/(1+s) for t in x));t=u[0]
    beta=F(rng.randrange(1,100),3)
    dt=[-a/2 for a in u[1:]]; d2t=[-t/4]*3
    sqd=sum((beta*a)**2 for a in dt)
    second=sum(beta*a for a in d2t)+sqd
    eq(sqd/(4*beta),second/(4*beta)+F(3,16)*t,'native_repeated_face')

# Rational, noncommuting actual factors in common X-eigenbasis. X eigenvalues
# are rational squares so native half-clock factors are exact ratios.
for _ in range(36):
    n=4
    beta=R(rng.randrange(3,30))/2;r=R(1)/4
    k=sp.diag(*[R(rng.randrange(2,8))/6 for _ in range(n)])
    vec=sp.Matrix([rng.randrange(1,9) for _ in range(n)])
    U=sp.eye(n)-2*vec*vec.T/(vec.T*vec)[0]
    a=[R(x)/4 for x in rng.sample(range(2,12),n)]
    X=U*sp.diag(*(x*x for x in a))*U.T
    C=k.inv()*X*k.inv()
    Q=-sp.diag(*[rng.randrange(1,10) for _ in range(n)])
    b=sp.diag(*[R(rng.randrange(1,10))/7 for _ in range(n)])
    J=sym(n);MC=sym(n);flip=sym(n)
    C1=MC-J/(8*beta)-flip/(2*r)
    Xdot=(Q*X+X*Q)/(4*beta)-3*(b*X+X*b)/16+k*C1*k
    kdot=(Q/(4*beta)-3*b/16)*k
    eq(Xdot,kdot*C*k+k*C1*k+k*C*kdot,'noncomm_tangent')
    site=(2*(Q*X+X*Q)-k*J*k)/(8*beta)+k*MC*k-k*flip*k/(2*r)
    es=U.T*site*U;eqv=U.T*Q*U;eb=U.T*b*U;ec1=U.T*k*C1*k*U;ex=U.T*Xdot*U
    for i,j in product(range(n),repeat=2):
        ehalf=a[i]/a[j];ci=(ehalf+1/ehalf)/2
        s2=(ehalf-1/ehalf)**2/4
        li=a[i]**2;lj=a[j]**2
        # Direct average of the two adjacent site contributions and their
        # adjacent repeated-trace terms; Haar occupies the central cut.
        trace=(R(3)/32)*(ehalf**2+2+1/ehalf**2)*eb[j,i]-(R(3)/4)*eb[j,i]
        direct=(ehalf+1/ehalf)/2*es[j,i]/(a[i]*a[j])+trace
        form=ci**2*eqv[j,i]/(2*beta)+ci*ec1[j,i]/(a[i]*a[j])+(3*ci**2/8-R(3)/4)*eb[j,i]
        eq(direct,form,'native_clock_centers')
        eq(form,ci*ex[j,i]/(a[i]*a[j])+R(3)/4*s2*eb[j,i],'complete_tangent_identity')
        if i!=j:
            hvar=R(rng.randrange(1,8))/3  # symbolic nonzero log-gap factor (not independent physical log)
            sh=(ehalf**2-1/ehalf**2)/2
            L=hvar*ex[j,i]/(li-lj)
            eq(form,sh/hvar*L+R(3)/4*s2*eb[j,i],'log_divided_difference')

# exact actual Weyl/CAR Gaussian source checks; finite mode algebra only.
def car(q):
    n=1<<q
    out=[]
    for i in range(q):
        M=sp.zeros(n)
        for s in range(n):
            if s>>i&1:
                j=s^(1<<i);sign=(-1)**((s&((1<<i)-1)).bit_count())
                M[j,s]=sign
        out.append(M)
    return out
def gamma_ext(M):
    q=M.rows;n=1<<q
    out=sp.zeros(n)
    ind=[[j for j in range(q) if s>>j&1] for s in range(n)]
    for i,j in product(range(n),repeat=2):
        if len(ind[i])==len(ind[j]):out[i,j]=M.extract(ind[i],ind[j]).det() if ind[i] else 1
    return out
def gaussian(r,B,A,cs):
    q=B.rows;n=1<<q
    P=-sum((A[i,j]*cs[i]*cs[j] for i,j in product(range(q),repeat=2)),sp.zeros(n))/(2*r)
    L=sum((P**l/sp.factorial(l) for l in range(q//2+1)),sp.zeros(n))
    return L*B.det()*gamma_ext(r*B.inv())*L.T
for q in (2,3,4):
    cs=car(q);n=1<<q
    n_op=sp.diag(*[s.bit_count() for s in range(n)])
    for _ in range(4):
        r=R(1)/4
        H=matrand(q);B=sp.eye(q)+H*H.T/20
        A=matrand(q);A=(A-A.T)/7
        if A==sp.zeros(q):A[0,1]=R(1)/5;A[1,0]=-A[0,1]
        C=gaussian(r,B,A,cs)
        phi=sum((b*C*b.T+b.T*C*b for b in cs),sp.zeros(n))
        D=phi*C.inv()
        eq(C*phi,phi*C,'actual_held_gaussian_flip')
        eq(D[0,0],r*sp.trace(B.inv()),'native_vacuum_scalar')
        eq(D,D.T,'actual_D_selfadjoint')
        rr=R(3)/2
        Rn=sp.diag(*[rr**s.bit_count() for s in range(n)])
        Ct=gaussian(r*rr**2,B,A,cs)
        eq(Ct,Rn*C*Rn,'native_hopping_congruence')
        assert (n_op*C-C*n_op)[:,n-1] != sp.zeros(n,1)
        counted('top_state_nonconservation')
        # Pointwise non-affinity check: flip commutes C but hopping block does not.
        hop=(n_op*C+C*n_op)/2
        assert C*hop-hop*C!=sp.zeros(n)
        counted('native_hopping_noncommutation')

# Actual 3D Wilson adjoint AP closed walks. Single nonseam link modified
# by SO(3) diag(-1,-1,1) (fundamental unit quaternion Pure i).
# Trace deficit equals 8 times signed count of closed walks with odd
# traversal parity (two colors, two spins, per-loop deficit factor two).
for N in (6,8):
    sites=list(product(range(N),repeat=3)); idx={x:i for i,x in enumerate(sites)}
    e0=idx[(1,1,1)];e1=idx[(2,1,1)];edges={frozenset((e0,e1))}
    nbr=[]
    for x in sites:
        row=[]
        for i in range(3):
            for dx in (-1,1):
                y=list(x);seam=(y[i]+dx<0 or y[i]+dx>=N);y[i]=(y[i]+dx)%N
                j=idx[tuple(y)];row.append((j,-1 if seam else 1,int(frozenset((idx[x],j)) in edges)))
        nbr.append(row)
    L=N+2
    odd_closed=[0]*(L+1)
    for start in range(len(sites)):
        curr={(start,0):1}
        for n in range(1,L+1):
            nxt=defaultdict(int)
            for (u,par),v in curr.items():
                for z,sg,flip in nbr[u]:
                    nxt[z,par^flip]+=sg*v
            curr=nxt
            odd_closed[n]+=curr.get((start,1),0)
    assert 8*odd_closed[4]>=8
    for n in range(1,L+1):
        d=8*odd_closed[n]
        if n<N:assert d>=0
        assert abs(d)<=16*n*6**(n-1)
        counted('native_AP_anchored_walk')
# Actual uniform cofinal tail (explicit example interval within 6κ<1).
rho=F(78,100);kmin=F(12,100)
for N in (64,80,100):
    tail=F(16,6)*rho**N*(F(N,1)/(1-rho)+rho/(1-rho)**2)
    assert tail<8*kmin**4
    counted('native_anchored_geometric_tail')

# algebraic R127 error conversion h^4 K≤H0² W²
for H0 in (F(1,2),F(1),F(3,2)):
    for h in (F(1,10),H0/2,H0):
        for W in (F(1,96),F(1,32),F(1,8),F(3,4)):
            K=W*W/(W*W+h*h)
            assert h**4*K<=H0*H0*W*W
            counted('trace_residual_budget')
print(f'PASS {len(pins)} actual source pins; '+ '; '.join(f'{k}={v}' for k,v in checks.items()))
