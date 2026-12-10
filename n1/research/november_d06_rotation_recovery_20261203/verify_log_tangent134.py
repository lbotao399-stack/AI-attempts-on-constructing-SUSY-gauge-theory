#!/usr/bin/env python3
"""Exact finite native Gaussian/transport/pair checks, not a physical spectral simulation."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random
import hashlib
import sympy as sp

here = Path(__file__).resolve().parent
root = here.parent
repo = here.parents[2]
scope = 'n1/research/november_d06_rotation_recovery_20261203/'
pins = {
 'r133_research/diagonal_tangent133.md': '3107243a7e4332a9d8fe53f532a48e708c14ee72',
 'r133_research/diagonal_hopping133.md': 'b8d87a59afe562f2e565b9e4d03da6e9cf56af73',
 'r116_research/fermion_stress116.md': '9e596893d82c9b2b042393efe0a6ad689a0c2fde',
 'r117_research/flip117.md': '2f262908c32852321d5754cd941755124641bc73',
 'r117_research/sandwich117.md': 'e91501096e72978cbbaed5c09857360d7c7a5d45',
 'r117_research/sandwich_review117.md': '615a90896c0123fc50f5932cb826fd5c0d5b7884',
 'r116_research/hessian_candidate116.md': '08adb4dee4839c4e14df91edc954df05e4445e87',
 'r113_research/electric_fsum_lead113.md': '1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
 'r127_research/ward127.md': 'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r130_research/reverse_gate130.md': 'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'n1/research/continuum_20261124/all_slab_majorana_transfer.md': 'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md': '75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md': 'c0622959cf28b586e86b71bf18abdea4ca146998',
}
def gitblob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for p,h in pins.items():
    name=Path(p).name
    native=p if p.startswith('n1/') else scope+name
    candidates=[root/p,here/name,repo/native,repo.parent/'historical'/native,
                root/'r133_leads/replay_repo'/native,root/'r132_leads/historical'/native]
    assert any(c.is_file() and gitblob(c.read_bytes())==h for c in candidates),(p,h)

checks=defaultdict(int)
rng=Random(134021)
def eq(a,b,name):
    assert a==b, name
    checks[name]+=1

def car(q):
    n=1<<q
    out=[]
    for i in range(q):
        M=sp.zeros(n)
        for state in range(n):
            if state>>i&1:
                M[state^(1<<i),state]=(-1)**((state&((1<<i)-1)).bit_count())
        out.append(M)
    return out

def gamma_ext(M):
    q=M.rows;n=1<<q
    out=sp.zeros(n)
    ind=[[j for j in range(q) if state>>j&1] for state in range(n)]
    for i,j in product(range(n),repeat=2):
        if len(ind[i])==len(ind[j]):
            out[i,j]=M.extract(ind[i],ind[j]).det() if ind[i] else 1
    return out

def matrand(q):
    return sp.Matrix(q,q,lambda i,j:sp.Rational(rng.randrange(-4,5),7))

def adj(M): return M.conjugate().T

def sym(M): return (M+adj(M))/2

def expM(M,l):
    return sum((M**i/sp.factorial(i) for i in range(l+1)),sp.zeros(M.rows))

# Exact positive Gaussian Cholesky fixtures with all occupations. Select SPD
# rational Q and B=r Q^-2, thus even its native Cholesky is exactly rational.
# These are complete Gaussian CAR source identities, not full Wilson lattices.
nonzero_skew=nonunitary_correction=0
for q in (2,3,4):
    cs=car(q); n=1<<q
    gammas=sum(([c+c.T,sp.I*(c-c.T)] for c in cs),[])
    for sample in range(3):
        r=sp.Rational(1,4)
        H=matrand(q);Q=sp.eye(q)+H*H.T/20
        B=r*Q.inv()*Q.inv();M=matrand(q);A=(M-M.T)/3
        P=-sum((A[i,j]*cs[i]*cs[j] for i,j in product(range(q),repeat=2)),sp.zeros(n))/(2*r)
        L=expM(P,q//2)
        J=L*gamma_ext(Q)
        C=J*adj(J)
        eq(C,L*gamma_ext(r*B.inv())*adj(L),'original_gaussian_cholesky')
        CI=C.inv()
        S=sp.Matrix(2*q,2*q,lambda i,j:sp.expand(sp.trace(C*gammas[i]*CI*gammas[j])/n))
        for i,g in enumerate(gammas):
            rhs=sum((S[i,j]*gammas[j] for j in range(2*q)),sp.zeros(n)).applyfunc(sp.expand)
            eq((C*g*CI).applyfunc(sp.expand),rhs,'native_linear_CAR')
        eq((S*S.T).applyfunc(sp.expand),sp.eye(2*q),'CAR_transpose_orthogonal')
        eq(adj(S),S,'positive_C_modular_hermitian')
        for profile in ([sp.Rational(1)]*q,[sp.Rational(i-1,3) for i in range(q)],[sp.Rational(rng.randrange(-3,4),5) for i in range(q)]):
            f=sum(([v,v] for v in profile),[])
            D=sum((profile[i]*(cs[i]*C*cs[i].T+cs[i].T*C*cs[i]) for i in range(q)),sp.zeros(n))*CI
            Phi=D*C
            def bil(coef):
                return sum((coef(i,j)*gammas[i]*gammas[j] for i,j in product(range(2*q),repeat=2)),sp.zeros(n)).applyfunc(sp.expand)
            DD=bil(lambda i,j:f[i]*S[i,j]/2)
            DS=bil(lambda i,j:S[i,j]*f[j]/2)
            Bf=bil(lambda i,j:(f[i]+f[j])*S[i,j]/4)
            Uf=bil(lambda i,j:(f[i]-f[j])*S[i,j]/4)
            eq(DD,D,'weighted_ordered_flip')
            eq(DS,adj(D),'weighted_adjoint_reverse')
            eq(Bf,sym(D),'raw_symmetric_endpoints')
            eq(Uf,(D-adj(D))/2,'raw_skew_endpoints')
            eq(adj(Uf),-Uf,'raw_skew_adjoint')
            eq(adj(Bf),Bf,'raw_Hermitian_adjoint')
            # Reanchor every ordered endpoint pair to p-independent spatial
            # nearest-neighbor currents on a chain of the finite fixture.
            G=[sp.zeros(n) for i in range(q-1)]
            for i,j in product(range(2*q),repeat=2):
                x,y=i//2,j//2
                for e in range(min(x,y),max(x,y)):
                    G[e]+= (1 if x<y else -1)*S[i,j]*gammas[i]*gammas[j]/4
            G=[(a-adj(a)).applyfunc(sp.expand)/2 for a in G]
            GG=sum(((profile[e]-profile[e+1])*a for e,a in enumerate(G)),sp.zeros(n))
            eq(GG,Uf,'p_independent_raw_bond_current')
            JI=J.inv()
            h=JI*Phi*adj(JI)
            Hb=sym(JI*Bf*J)
            Rf=sym(JI*Uf*J)
            eq(h,Hb+Rf,'actual_relative_addends')
            eq(h,adj(h),'relative_Hermitian')
            eq(Rf,sum(((profile[e]-profile[e+1])*sym(JI*a*J) for e,a in enumerate(G)),sp.zeros(n)),'relative_bond_current')
            if len(set(profile))==1:
                eq(Uf,sp.zeros(n),'constant_profile_exact_kill')
                eq(Rf,sp.zeros(n),'constant_profile_relative_kill')
            else:
                nonzero_skew+=int(Uf!=sp.zeros(n))
                nonunitary_correction+=int(Rf!=sp.zeros(n))
assert nonzero_skew and nonunitary_correction
checks['nonzero_skew_controls']=nonzero_skew
checks['nonunitary_conjugation_controls']=nonunitary_correction

# Original periodic stored cubic edges, antiperiodic sign on every seam,
# signed noncommuting adjoint rotations (SO(3) signed permutations). Compare
# original start-rooted nonbacktracking sums to independently edge-reanchored
# prefix/suffix traversal sums, preserving the entire directed transport.
I=(1,2,3)
rots=[I,(1,3,-2),(-3,2,1),(2,-1,3)]
def compose(A,B):return tuple((1 if b>0 else -1)*A[abs(b)-1] for b in B)
def inv(A):
    B=[0]*3
    for i,a in enumerate(A):B[abs(a)-1]=(1 if a>0 else -1)*(i+1)
    return tuple(B)
assert compose(rots[1],rots[2])!=compose(rots[2],rots[1])
N=4
sites=list(product(range(N),repeat=3))
f={x: rng.randrange(-20,21) for x in sites}
@lru_cache(None)
def step(x,d):
    i,sg=d//2,(1 if d%2==0 else -1)
    y=list(x);y[i]=(y[i]+sg)%N;y=tuple(y)
    base=x if sg==1 else y
    g=rots[(base[0]+2*base[1]+3*base[2]+i)%4]
    ap=-1 if base[i]==N-1 else 1
    A=tuple(ap*a for a in g)
    if sg<0:A=inv(A)
    return y,A
for x in sites:
    for d in range(6):
        y,T=step(x,d);z,U=step(y,d^1)
        eq((z,compose(T,U)),(x,I),'native_AP_inverse_edge')

@lru_cache(None)
def paths(x,n,forbid):
    if n==0:return ((x,I),)
    out=[]
    for d in range(6):
        if d==forbid:continue
        y,A=step(x,d)
        out.extend((z,compose(A,T)) for z,T in paths(y,n-1,d^1))
    return tuple(out)
for n in range(1,5):
    direct=defaultdict(int);anchored=defaultdict(int);count=0;acount=0
    for x in sites:
        for y,T in paths(x,n,-1):
            direct[x,y,T]+=f[x]-f[y]
            count+=1
    eq(count,len(sites)*6*5**(n-1),'native_NB_path_count')
    for z in sites:
        for i in range(3):
            ep,unused=step(z,2*i)
            delta=f[z]-f[ep]
            for orientation in (0,1):
                d=2*i+orientation
                tail=z if orientation==0 else ep
                head,A=step(tail,d)
                for k in range(n): # number before the marked crossing
                    # Prefix is generated backwards from tail and may not
                    # start along the marked crossing orientation.
                    for x,P in paths(tail,k,d):
                        for y,S in paths(head,n-k-1,d^1):
                            T=compose(compose(inv(P),A),S)
                            anchored[x,y,T]+=delta if orientation==0 else -delta
                            acount+=1
    eq(acount,n*count,'marked_crossing_bijection')
    eq({k:v for k,v in direct.items() if v},{k:v for k,v in anchored.items() if v},'native_signed_path_gradient_reanchor')
    checks['actual_path_transport_records']+=count+acount

# Exact ratio with both finite thermal arcs. E(R) coefficient with p_i
# removed: (1−q)(1−q^(N−1)); strict DC coefficient as in R127.
for q in (F(1,16),F(1,4),F(3,5),F(9,10),F(99,100),F(9999,10000)):
    for N in (2,4,8,22,64):
        D=(1-q**N)*(1+q)/(1-q)
        E=(1-q)*(1-q**(N-1))
        sigma=(1-q*q)/(2*q)
        rat=(1+q)**3/(4*q*q)*(1-q**N)/(1-q**(N-1))
        eq(D*sigma*sigma,rat*E,'strict_pair_exact_ratio')
        assert 0<rat<=4/(q*q)
        checks['strict_pair_price']+=1
for W in (F(1,256),F(1,32),F(1,8),F(1)):
    for d in (F(0),F(1,1000),F(1,2),F(1)):
        P=F(13,7);e=P*W**3
        assert W*W*e <= P*W*W*(W**3+W*d)
        checks['active_target_budget']+=1
print('PASS',len(pins),'actual immutable source pins;', '; '.join(f'{k}={v}' for k,v in checks.items()))
