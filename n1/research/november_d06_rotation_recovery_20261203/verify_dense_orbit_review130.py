"""Exact independent R130 orbit review. Finite algebra/Haar fixtures, not thermal numerics."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product, combinations
from pathlib import Path
from hashlib import sha1
from math import comb, prod
HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
PINS={
 'dense_orbit130.md':'2387c8c7e780e60bf45b1422bd8e43468b46aecf',
 'screw_density128.md':'cfd2e8ce1e784267a3c4863f756fe414720a9cb5',
 'screw128.md':'fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c',
 'dense_annulus129.md':'7c0ccf958c34e7de3eb66174c03c8835722dbfbc',
 'dense_bridge129.md':'34d939677164e4aa575f9c008763cc22d6a5e2ad',
 'dense_annulus_review129.md':'00e6d380fc0f55c280e60324b38f2583bfd820ed',
 '../../../archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
}
for name,h in PINS.items():
    b=(HERE/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h, name

# Independent exact SU(2) Haar polynomial audit.  Uniform S^3 quaternion Haar,
# homogeneous symmetric powers, sphere monomials.  Complex rational arithmetic.
Z=(F(0),F(0)); O=(F(1),F(0)); I=(F(0),F(1)); NEG=(-F(1),F(0))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a):return (a[0],-a[1])
def sc(a,r):return (a[0]*r,a[1]*r)
def csum(xs):
    s=Z
    for a in xs:s=add(s,a)
    return s
def cp_add(a,b):
    out=defaultdict(lambda:Z,a)
    for i,v in b.items():out[i]=add(out[i],v)
    return {i:v for i,v in out.items() if v!=Z}
def cp_mul(a,b):
    out=defaultdict(lambda:Z)
    for i,v in a.items():
        for j,u in b.items():
            k=tuple(s+t for s,t in zip(i,j));out[k]=add(out[k],mul(v,u))
    return {i:v for i,v in out.items() if v!=Z}
def cp_cj(a):return {i:cj(v) for i,v in a.items()}
def cp_sc(a,s):return {i:sc(v,s) for i,v in a.items() if sc(v,s)!=Z}
def cp_one():return {(0,0,0,0):O}
q=[{tuple(int(i==j) for i in range(4)):O} for j in range(4)]
def cp_i(a):return {i:mul(I,v) for i,v in a.items()}
a=cp_add(q[0],cp_i(q[1])); b=cp_add(q[2],cp_i(q[3]))
c=cp_sc(cp_cj(b),-1);d=cp_cj(a)
def cp_pow(a,k):
    s=cp_one()
    for _ in range(k):s=cp_mul(s,a)
    return s
def haar_mono(exp):
    if any(a%2 for a in exp):return F(0)
    n=sum(exp)//2
    return F(prod(prod(range(1,k,2)) for k in exp),prod(4+2*j for j in range(n)))
def haar_inner(a,b):return csum(sc(mul(u,cj(v)),haar_mono(tuple(x+y for x,y in zip(i,j))))
                                for i,u in a.items() for j,v in b.items())
# Use exact Schur's orthogonality against all coefficients, rather than evaluating
# a finite set of group points. Raw coefficient_i(column k) uses binomial weights.
pws={}
for n in range(5):
    for k in range(n+1):
        for i in range(n+1):
            co={}
            for j in range(max(0,i-k),min(i,n-k)+1):
                co=cp_add(co,cp_sc(cp_mul(cp_mul(cp_pow(a,n-k-j),cp_pow(c,j)),
                                           cp_mul(cp_pow(b,k-i+j),cp_pow(d,i-j))),
                                      comb(n-k,j)*comb(k,i-j)))
            pws[n,i,k]=co
pwchecks=0
for (n,i,k),A in pws.items():
    for (m,j,l),B in pws.items():
        expected=F(comb(n,i),comb(n,k)*(n+1)) if (n,i,k)==(m,j,l) else F(0)
        assert haar_inner(A,B)==(expected,F(0)),(n,i,k,m,j,l)
        pwchecks+=1

# Actual cubic torus geometry; directional trees with precisely N−1 tested
# orientation links, exact count of free edges and retained triangular faces.
# Exhaust all shifts on three grids with real periodic coordinates.
geom=0; rosters=0; subguards=0
for n in (4,6,8):
    sites=list(product(range(n),repeat=3)); V=n**3
    edges=[(x,j) for x in sites for j in range(3)]
    def sh(x,j):return tuple((a+int(k==j))%n for k,a in enumerate(x))
    def translate(x,d):return tuple((a+b)%n for a,b in zip(x,d))
    for axis in range(3):
        # Root and lexicographic parent tree in the two perpendicular layers,
        # joined by the axis line; one parent for each nonroot, no wrap.
        order=tuple(j for j in range(3) if j!=axis)+(axis,)
        tree=set()
        for x in sites:
            if x==(0,0,0):continue
            j=next(j for j in order if x[j])
            y=tuple(a-int(k==j) for k,a in enumerate(x));tree.add((y,j))
        assert len(tree)==V-1
        assert sum(j==axis for x,j in tree)==n-1
        L=len(set(edges)-tree);M=2*(n-1)*n*n
        assert L==2*V+1 and 3*(L-M)-L==2*(-V+3*n*n+1)
        geom+=1
    faces=[]
    for x in sites:
        if x[0]==n-1:continue
        for i in (1,2):
            fresh=(sh(x,0),i)
            support=frozenset((fresh,(x,i),(x,0),(sh(x,i),0)))
            assert len(support)==4
            faces.append((fresh,support))
    assert len(faces)==2*(n-1)*n*n and len(set(e for e,_ in faces))==len(faces)
    # Include irregular chosen-face lists to verify descending integration guard.
    for stride in (1,2,3,5,7,11):
        for off in range(stride):
            chosen=faces[off::stride]
            pending={e:S for e,S in chosen}
            for e in sorted(pending,key=lambda e:(-e[0][0],e)):
                del pending[e]
                assert all(e not in S for S in pending.values())
                subguards+=1
    # Highly differing rosters plus a genuine short-orbit check.
    labels={(x,j):(x[0]+n*x[1]+n*n*x[2])*3+j for x,j in edges}
    periodic={(x,j):(x[0]%2)+2*j for x,j in edges}
    for d in sites:
        rr=tuple(labels[translate(x,d),j] for x,j in edges)
        r0=tuple(labels[x,j] for x,j in edges)
        short=tuple(periodic[translate(x,d),j] for x,j in edges)
        if d!=(0,0,0):
            for j in range(3):assert sum(labels[x,j]!=labels[translate(x,d),j] for x in sites)==V
        assert (short==tuple(periodic[e] for e in edges))==(d[0]%2==0)
        assert (rr==r0)==(d==(0,0,0))
        rosters+=1

# Actual finite even-periodic translation representation with multiplicity and
# nontrivial signed internal transport.  Verify pinching on general non-diagonal
# positive states, momentum probabilities, and phase blindness for local guards.
ph=(O,I,NEG,(F(0),-F(1)))
lengths=(4,4,2);basis=[(o,t,f) for o,l in enumerate(lengths) for t in range(l) for f in range(2)]
D=len(basis);ix={v:j for j,v in enumerate(basis)}
def U1(v):
    o,t,f=v
    # A unitary gauge of the periodic regular shift. Vary both internal
    # indexing and phase by the roster, including the last-to-first seam.
    l=lengths[o]; old=f^(t%2); new=old^((t+1)%l%2)
    phase=(old+o)*(((t+1)%l)-t)
    return (o,(t+1)%l,new),ph[phase%4]
def Ud(v,d):
    z=O
    for _ in range(d):v,a=U1(v);z=mul(z,a)
    return v,z
for v in basis:assert Ud(v,4)==(v,O)
def trans(psi,d):
    ans=[Z]*D
    for last,p in zip(basis,psi):
        new,z=Ud(last,d);ans[ix[new]]=mul(z,p)
    return ans
def rho_of(vs):return [[csum(mul(psi[i],cj(psi[j])) for psi in vs) for j in range(D)] for i in range(D)]
def pin(rho):return [[rho[i][j] if basis[i][0]==basis[j][0] else Z for j in range(D)] for i in range(D)]
def trU(rho,d):
    return csum(mul(rho[i][ix[v2]],a) for i,v in enumerate(basis) for v2,a in [Ud(v,d)])
def tr(rho):return sum(rho[i][i][0] for i in range(D))
def momentum(rho,k):
    p=sc(csum(mul(ph[(-k*d)%4],trU(rho,d)) for d in range(4)),F(1,4))
    assert p[1]==0 and p[0]>=0
    return p[0]
def trA(rho,A):return csum(mul(rho[i][j],A[j][i]) for i in range(D) for j in range(D))
# Arbitrary operator with same-orbit off-diagonal-roster blocks zero; permit
# all internal multiplicities and cross-orbit blocks, as the physical guard does.
A=[[((F((3*i+7*j)%11)-5),F((i-j)%5-2))
    if basis[i][0]!=basis[j][0] or basis[i][1]==basis[j][1] else Z for j in range(D)] for i in range(D)]
phase_tests=0
for seed in range(1,12):
    psi=[(F((seed+7*i)%13-6),F((2*seed+5*i)%11-5)) for i in range(D)]
    rho=rho_of([trans(psi,d) for d in range(4)])
    r=pin(rho)
    assert tr(r)==tr(rho)
    for d in range(4):assert trU(r,d)==trU(rho,d)
    p=[momentum(r,k) for k in range(4)]
    assert sum(p)==tr(r)
    # Remove short orbit as P-accepted subset, not as a claim about original Gibbs weight.
    r=[[r[i][j] if basis[i][0]<2 and basis[j][0]<2 else Z for j in range(D)] for i in range(D)]
    for k in range(4):
        rp=[[mul(mul(ph[(k*basis[i][1])%4],r[i][j]),ph[(-k*basis[j][1])%4])
             for j in range(D)] for i in range(D)]
        for d in range(4):assert trU(rp,d)==mul(ph[(-k*d)%4],trU(r,d))
        assert trA(r,A)==trA(rp,A)
        for j in range(4):assert momentum(rp,j)==momentum(r,(j+k)%4)
        assert all(rp[i][i]==r[i][i] for i in range(D))
        phase_tests+=1

# Noncommuting projection test with rank-one magnetic Q and multiple complete
# orbit projectors, all exact in rational arithmetic, including rejected blocks.
D=12; os=[i//3 for i in range(D)]; P={i for i in range(D) if os[i]!=3}
def norm2(x):return sum(a*a for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def pick(x,S):return tuple(a if i in S else F(0) for i,a in enumerate(x))
orb={o:{i for i in range(D) if os[i]==o} for o in range(4)}
leak=0; cap_checks=0
for seed in range(1,24):
    v=tuple(F((seed*5+7*i)%17-8) for i in range(D));vv=norm2(v)
    if not vv:continue
    Q=lambda x:tuple(a*dot(v,x)/vv for a in v)
    qcap=max(norm2(pick(v,orb[o]))/vv for o in range(3))
    for s in range(1,11):
        x=tuple(F((seed*s+3*i)%13-6) for i in range(D));xx=norm2(x)
        if not xx:continue
        px=pick(x,P);qx=Q(x);pq=pick(qx,P);qp=Q(px)
        ep=norm2(x)-norm2(px);eq=norm2(x)-norm2(qx)
        assert ep>=0 and eq>=0
        assert norm2(qp)==xx-ep-norm2(tuple(a-b for a,b in zip(px,qp)))
        assert norm2(pq)==xx-eq-norm2(tuple(a-b for a,b in zip(qx,pq)))
        for count in range(1,5):
            for R in combinations(range(4),count):
                E=set().union(*(orb[o] for o in R))
                r0=pick(tuple(a-b for a,b in zip(x,px)),E)
                r1=pick(pick(tuple(a-b for a,b in zip(x,qx)),P),E)
                r2=pick(pq,E)
                assert tuple(a+b+c for a,b,c in zip(r0,r1,r2))==pick(x,E)
                assert norm2(r0)<=ep and norm2(r1)<=eq and norm2(r2)<=count*qcap*xx
                if count==1 and norm2(pq):
                    # Postselected point probabilities and exact cap normalization.
                    assert norm2(r2)<=qcap*xx
                    cap_checks+=1
                leak+=1
print(f'PASS {len(PINS)} immutable inputs; {pwchecks} exact SU(2) S^3 Haar orthogonality integrals; {geom} directional tree/exponent counts, {subguards} irregular triangular elimination steps, {rosters} periodic full-roster shifts; {phase_tests} positive even C4 orbit-pinching and phase-shift states; {leak} noncommuting list leakage and {cap_checks} postselection cap fixtures.')
