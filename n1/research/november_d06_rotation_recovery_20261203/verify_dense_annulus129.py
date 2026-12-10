"""Exact finite source/geometry and quantum-instrument controls; no simulation of 4D SYM."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from hashlib import sha1
from pathlib import Path
from math import prod, comb

here=Path(__file__).resolve().parent
pins={
 "screw128.md":("r128_research","fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c"),
 "screw_review128.md":("r128_research","b1c9a364c10a1f2aa3d946c0e3dfb390be4f43e0"),
 "screw_density128.md":("r128_research","cfd2e8ce1e784267a3c4863f756fe414720a9cb5"),
 "screw_density_review128.md":("r128_research","eb02e2b62b8ea357922b4288af57207aa1bcdd97"),
 "electric_bernstein119.md":("r119_research","7d9e86587f766ce563a97d0278a525b7e9adea10"),
 "electric_bernstein_review119.md":("r119_research","f4917cc5573912815f2636114d306ee8bd0e0053"),
 "source_transfer_theorem.md":("r128_leads/flat_replay","75324f1cb1179284b54652d2eb2dc8f16e2087a5")}
for n,(rel,h) in pins.items():
    found=False
    pp=[here/n, here.parent/rel/n]
    if n=="source_transfer_theorem.md":
        pp += [root/"archive/dormant_routes/native_25_26/stage25_20261124"/n for root in here.parents]
    for p in pp:
        if p.is_file():
            b=p.read_bytes()
            if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h:
                found=True;break
    assert found,(n,h)

# Genuine 3D cubical plaquettes. Rows over F2 select a maximal boundary basis;
# columns on that basis generate all pairwise-independent sign flips, including
# shared edges. Enumerate the entire 2^14 sign cube for N=2.
def step(x,i,N):return tuple((v+(i==j))%N for j,v in enumerate(x))
def rosters(N):
    sites=list(product(range(N),repeat=3)); edges=[(x,i) for x in sites for i in range(3)]
    index={e:i for i,e in enumerate(edges)}
    faces=[[(x,i),(step(x,i,N),j),(step(x,j,N),i),(x,j)]
            for x in sites for i,j in combinations(range(3),2)]
    rows=[sum(1<<index[e] for e in f) for f in faces];return sites,edges,faces,rows
def basis(vecs):
    piv={};selected=[]
    for j,v in enumerate(vecs):
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=v;selected.append(j);break
            v^=piv[k]
    return selected
rng=Random(1293107)
ranks=[];signChecks=0
for N in (2,3,4,5,6):
    sites,edges,faces,rows=rosters(N); J=2*N**3-2
    S=basis(rows);assert len(S)==J
    columns=[sum(((rows[p]>>i)&1)<<j for j,p in enumerate(S)) for i in range(len(edges))]
    C=basis(columns);assert len(C)==J;ranks.append(J)
    if N==2:
        flip={0}
        for i in C:flip|={x^columns[i] for x in flip}
        assert len(flip)==2**J and max(flip)==2**J-1
    # Exact actual SU2 diagonal cyclic order-six link data, with Tr/2 nonzero.
    phase={e:rng.randrange(6) for e in edges};sign=lambda n:int(n%6 in (2,3,4))
    def ps(f):return sign(phase[f[0]]+phase[f[1]]-phase[f[2]]-phase[f[3]])
    init=[ps(f) for f in faces]
    for trial in range(8):
        mask=rng.getrandbits(len(edges))
        for i,e in enumerate(edges):phase[e]=(phase[e]+3*((mask>>i)&1))%6
        assert [ps(f) for f in faces]==[b^((mask&r).bit_count()%2) for b,r in zip(init,rows)]
        for i,e in enumerate(edges):phase[e]=(phase[e]+3*((mask>>i)&1))%6
        signChecks+=len(faces)

# Nonabelian Q8 subset of SU2, indexed by (axis,sign) as exact unit quaternions.
G=[tuple(s*int(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
def mul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q+y*v+z*p-x*r,w*r+z*v+x*q-y*p)
mt=[[G.index(mul(a,b)) for b in G] for a in G]
iv=[next(j for j in range(8) if mt[i][j]==0) for i in range(8)]
def m(*args):
    s=0
    for x in args:s=mt[s][x]
    return s
L=[F(35,8),F(5,8)]+[F(1,2)]*6 # normalized Haar density, strictly positive, central
assert sum(L)==8
K=[sum((L[a]*L[m(iv[a],b)] for a in range(8)),F(0))/8 for b in range(8)]
assert sum(K)==8
E=lambda f,p:sum(f(i)*p[i] for i in range(8))/8
D2=lambda i:2*(1-G[i][0])
assert E(lambda i:G[i][0],L)**2==E(lambda i:G[i][0],K)
for r2 in range(1,17):
    # triangle using squared thresholds: d(H)>r and d(H')≤r/2 imply d(HH')>r/2.
    assert all(4*D2(m(i,j))>r2 for i,j in product(range(8),repeat=2)
               if D2(i)>r2 and 4*D2(j)<=r2)
    assert E(lambda i:int(D2(i)>r2),L)*E(lambda i:int(4*D2(i)<=r2),L)<=E(lambda i:int(4*D2(i)>r2),K)

# Gauge-frame second-half product on 3-cycle: rooted tree plus closing bond.
# Fractions have a common denominator so calculate with integers then normalize.
hw=[int(v*8) for v in L];assert sum(hw)==64
treeChecks=0
for choice in range(32):
    U=[rng.randrange(8) for _ in range(3)]; Y=[rng.randrange(8) for _ in range(3)]
    calc=lambda i,ga,gb:hw[m(iv[Y[i]],ga,U[i],iv[gb])]
    for root in range(8):
        cut=full=0
        for a,b in product(range(8),repeat=2):
            tree=calc(0,root,a)*calc(1,a,b)
            cut+=tree;full+=tree*calc(2,b,root)
        assert cut==64**2 and full<=max(hw)*cut;treeChecks+=1
# Directed matchings cannot overcount reversed 2-cycles or lose a volume to tree deletion.
matchingChecks=0
for N in (2,3,4,5):
    sites=list(product(range(N),repeat=3));V=len(sites)
    for i in range(3):
        tree={x for x in sites if x[i]<N-1 and all(x[j]==0 for j in range(3) if j!=i)}
        labels={x:rng.randrange(4) for x in sites}
        for d in sites[1:]:
            nxt=lambda x:tuple((a+b)%N for a,b in zip(x,d))
            close=[(x,nxt(x)) for x in sites if abs(labels[x]-labels[nxt(x)])<=1]
            eligible=[pair for pair in close if set(pair).isdisjoint(tree)]
            assert len(eligible)>=len(close)-2*(N-1)
            used=set();picked=0
            for pair in eligible:
                if used.isdisjoint(pair):used.update(pair);picked+=1
            assert 3*picked>=len(eligible);matchingChecks+=1
# Actual finite spin dimension and match prices (not a probabilistic SYM model).
pwAtomChecks=0
for B in range(1,16):
    raw=[(n+1)**2*F(B**n,(B+1)**n) for n in range(3*B+2)]
    q=[v/sum(raw) for v in raw]
    for b in (0,1,2,4):
        for i in range(len(q)):
            assert sum(q[j] for j in range(len(q)) if abs(j-i)<=b)<=(2*b+1)*max(q)
            pwAtomChecks+=1

# Two commuting-with-translation but mutually noncommuting cutoffs; exact real matrices
# indexed by two free electric orbits each of size n, direct sum one fixed label. Verify
# the character block selection, dephasing, binomial moments and consecutive norm losses.
def tr(A):return sum(A[i][i] for i in range(len(A)))
def trans(A):return list(map(list,zip(*A)))
def prodm(A,B):
    Bt=trans(B);return [[sum(x*y for x,y in zip(r,c)) for c in Bt] for r in A]
def sub(A,B):return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def nb(A):return sum(x*x for r in A for x in r)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def power(A,m):
    P=eye(len(A))
    for _ in range(m):P=prodm(P,A)
    return P
qChecks=0
for n in (3,4,5):
    size=2*n+1;I=eye(size);u=lambda x:x//n*n+(x%n+1)%n if x<2*n else x
    U=[[int(i==u(j)) for j in range(size)] for i in range(size)]
    P=[[int(i==j and i<n) for j in range(size)] for i in range(size)]
    T=[[F(9,25) if i==j and i<n else F(16,25) if i==j and n<=i<2*n
         else F(12,25) if abs(i-j)==n and max(i,j)<2*n else int(i==j==2*n)
         for j in range(size)] for i in range(size)]
    assert prodm(T,T)==T and prodm(T,U)==prodm(U,T) and prodm(P,T)!=prodm(T,P)
    # True positive X in this finite instrument test is B B* with simultaneous translation.
    B=[[F(2+(i==j),3) if i==2*n or j==2*n else F(1+((i-j)%n)+2*(i//n)+int(i==j),4)
        for j in range(size)] for i in range(size)]
    X=prodm(B,trans(B));assert prodm(U,X)==prodm(X,U)
    state=power(X,4); Z=tr(state); half=power(X,2)
    diag=[[state[i][i] if i==j else 0 for j in range(size)] for i in range(size)]
    for d in range(1,n):
        Ud=power(U,d)
        assert tr(prodm(Ud,diag))==diag[-1][-1]
        assert tr(prodm(Ud,state))==sum(state[j][i]*Ud[i][j] for i in range(size) for j in range(size))
    for m0 in (1,2,3):
        A=prodm(power(sub(I,U),m0),half); TA=prodm(T,A); PTA=prodm(P,TA)
        assert nb(A)-nb(PTA)==nb(sub(A,TA))+nb(sub(TA,PTA))
        lhs=nb(A)-nb(PTA)
        assert lhs<=3*(nb(sub(A,prodm(P,A)))+nb(sub(A,TA)))
        signed=sum((-1)**(j%2)*comb(2*m0,m0+j)*tr(prodm(power(U,j%n),state)) for j in range(-m0,m0+1))
        assert signed==nb(A)
        qChecks+=1
print(f"PASS {len(pins)} physical pins; 5 periodic cubical boundary ranks {ranks}, full 16384 sign orbit, {signChecks} actual SU2 face-sign transforms; {treeChecks} noncommuting Q8 tree contractions and half-increment tail guards; {matchingChecks} translated direction matchings, {pwAtomChecks} finite atom-window prices, {qChecks} noncommuting amplitude and screw tests.")
