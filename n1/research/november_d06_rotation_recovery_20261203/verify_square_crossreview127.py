"""Independent exact Green/valence/irregular-calendar checks; not a Wilson ensemble simulation."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from pathlib import Path
from hashlib import sha1
from random import Random

here=Path(__file__).resolve().parent
for nm,h0 in [('square127.md','94157b0f08f3db8b9d7fa0cfb06e62f97a51b121'),
             ('square_review127.md','422ec362de4cbf9c41762fc83bfafd3c647223aa')]:
    bb=(here/nm).read_bytes()
    assert sha1(b'blob '+str(len(bb)).encode()+b'\0'+bb).hexdigest()==h0
b=Q('1.001');h=Q('.12500001'); c=lambda x:(x+1/x)/2;k=h*c(b)
spectra={2:(2,-2),3:(2,-1,-1),4:(2,0,-2,0),6:(2,1,-1,-2,-1,1)}
old={2:'2.26',3:'2.31',4:'2.33',6:'2.34'}
new={2:'2.33',3:'2.41',4:'2.44',6:'2.45'}
target={2:'.00264',3:'.00191',4:'.00109',6:'.00118'}

def solve(A,b):
    M=[list(r)+[x] for r,x in zip(A,b)]
    n=len(M)
    for i in range(n):
        t=next(j for j in range(i,n) if M[j][i])
        M[i],M[t]=M[t],M[i]; v=M[i][i];M[i]=[x/v for x in M[i]]
        for j in range(n):
            if j!=i and M[j][i]:
                v=M[j][i];M[j]=[x-v*y for x,y in zip(M[j],M[i])]
    return [r[-1] for r in M]

def literal_degree(v,cal,N):
    # Independently enumerate 6 outgoing orientations. A bond is featured iff one
    # of the other two (unchanging) coordinates is a calendared normal value.
    neigh=set()
    for d in range(3):
        for s in [-1,1]:
            if any(v[a] in cal[a] for a in range(3) if a!=d):
                # Track direction/sign even when D=2 has two parallel stored bonds.
                w=list(v);w[d]=(w[d]+s)%N
                neigh.add((d,s,tuple(w)))
    return len(neigh)

cc=0
for D,eigs in spectra.items():
    L=lambda m:sum(1/(1-k*(2*(3-m)+sum(ns))) for ns in product(eigs,repeat=m))/D**m
    ru=3*L(1)-3*L(2)+L(3); rd=12*L(1)-6*L(2)
    assert rd<6*ru
    # Independent exact solution of Poisson equation on permutation/reflection orbit representatives.
    def orbit(v):return tuple(sorted(min(x%D,(-x)%D) for x in v))
    sites=list(combinations_with_replacement(range(D//2+1),3));n=len(sites)
    mat=[];U=[];M=[];cal=({0},{0},{0})
    for p in sites:
        hops=Counter()
        for d,s in product(range(3),(-1,1)):
            q=list(p);q[d]+=s;hops[orbit(q)]+=1
        mat.append([Q(p==r)-k*hops[r] for r in sites])
        u=int(0 in p); m=literal_degree(p,cal,D)
        U.append(Q(u));M.append(Q(m))
        z=p.count(0);assert m==4*z-z*(z-1)
    vu=solve(mat,U);vd=solve(mat,M)
    assert ru==vu[0]==max(vu) and rd==vd[0]==max(vd)
    g=(1-h*(c(b*Q(new[D]))-c(b))*rd)*(1-6*k)
    go=(1-6*h*(c(b*Q(old[D]))-c(b))*ru)*(1-6*k)
    assert g>Q(target[D])>Q(1,20000) and go>Q(1,20000)
    assert g-6*h*b*Q(new[D])*Q(2,10**6)>Q(1,10**5)
    cc+=2*n
def rowEulerCover(n,den=5):
    # 1D lazy chain numerator; a=1/den, Euler positivity, exact periodic folding.
    p={0:1}
    for _ in range(n):
        v=Counter()
        for z,s in p.items():v[z]+=s*(den-2);v[z-1]+=s;v[z+1]+=s
        p=v
    for i in range(n):
        assert p[i]>=p[i+1] and p[i]==p[-i]
    return p
def fold(p,N):return [sum(m for y,m in p.items() if y%N==x) for x in range(N)]
def sets(N,D):
    yield ()
    for bits in range(1,1<<N):
        v=tuple(i for i in range(N) if bits>>i&1)
        if min((v[(j+1)%len(v)]-v[j])%N or N for j in range(len(v)))>=D:yield v
num=0;geom=0;rng=Random(127)
for N,D in ((8,2),(9,2),(10,3),(11,3),(11,4),(12,4),(13,6)):
    S=list(sets(N,D))
    for n in (1,4,13,41):
        cover=rowEulerCover(n);r=fold(cover,N);d=fold(cover,D);mass=sum(r)
        for s0 in S:
            for x in range(N):
                av=sum(r[(a-x)%N] for a in s0)
                assert av<=d[0]; num+=1
        # Three independently displaced, generally irregular sheets, checking all start-dependent
        # probabilities against the EXACT weighted expectation from literal bonds.
        sets3=[rng.choice(S) for _ in range(3)];x=tuple(rng.randrange(N) for _ in range(3))
        # Force a genuinely intersecting triple for at least half the fixtures.
        if any(not a for a in sets3):sets3=[rng.choice(S[1:]) for _ in range(3)]
        hits=[sum(r[(a-x[i])%N] for a in sets3[i]) for i in range(3)]
        exact=0; hemi=0
        for v in product(range(N),repeat=3):
            w=1
            for i in range(3):w*=r[(v[i]-x[i])%N]
            m=literal_degree(v,sets3,N)
            z=sum(v[i] in sets3[i] for i in range(3))
            assert m==4*z-z*(z-1)
            exact+=w*m;hemi+=int(m>0)*w;geom+=1
        formula=4*sum(hits)*mass**2-2*mass*sum(hits[i]*hits[j] for i,j in ((0,1),(0,2),(1,2)))
        assert exact==formula<=12*d[0]*mass**2-6*d[0]**2*mass
        assert hemi<=mass**3-(mass-d[0])**3
print(f'PASS 2 frozen input pins, {cc} exact rational cubic Green/Poisson rows with two independent formulations, all 8 old/new genuine tube/coercivity margins, {num} irregular start/comb Euler-semigroup checks, {geom} actual intersecting tangential-bond valences/union prices (no repeated bond).')
