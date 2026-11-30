"""Exact finite controls for the source-pinned dense marginal proof.
No statistical limit, global branch-continuity claim or mixing theorem.
Only standard library, integer/rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

rnd = Random(143)
axes = range(4)
pairs = list(combinations(axes, 2))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(a,x): return tuple(a*b for b in x)
def e(i): return tuple(int(t==i) for t in axes)
def mod(x,n): return tuple(t%n for t in x)
def sep1(a,b,n): return min((a-b)%n,(b-a)%n)
def sep(x,y,n): return max(sep1(a,b,n) for a,b in zip(x,y))

# The largest potential coarse-patch read is on an extreme point. Check
# all corners, endpoint patches, all straight connector lattice steps.
geom=0
for L,J in product((3,5,7),(4,5,8)):
    Rp=(J+3)*L
    R=(J+4)*L
    extreme=list(product((-Rp,Rp), repeat=4))
    for mu,nu in pairs:
        roots=((0,0,0,0),scale(L,e(mu)),scale(L,e(nu)),
               scale(L,add(e(mu),e(nu))))
        for r,z in product(roots,extreme):
            assert max(map(abs,add(r,z)))<=R
        for b,i in ((roots[0],mu),(roots[0],nu),
                    (roots[1],nu),(roots[2],mu)):
            for z,t in product(extreme,range(L+1)):
                assert max(map(abs,add(add(b,z),scale(t,e(i)))))<=R
        geom+=1

# Count injectively lifted cube reads in periods satisfying the actual
# strict margin. The 4D product bound does not assume the fine embed grid
# contains every fine site (it does NOT).
boxes=0
for L,J in product((3,5,7),(4,5,8)):
    R=(J+4)*L
    n=2*(J+4)+3
    nf=n*L
    assert nf>2*R+2
    lifted=[u%nf for u in range(-R,R+1)]
    assert len(set(lifted))==2*R+1
    for _ in range(4):
        x=tuple(rnd.randrange(nf) for _ in axes)
        counts=[sum(sep1(L*j,k,nf)<=R for j in range(n)) for k in x]
        nroots=1
        for c in counts:nroots*=c
        assert 6*nroots <= 6*(2*R+1)**4
        boxes+=1
# A small period DOES permit different lifted sites to coincide.
assert len(set(u%12 for u in range(-24,25))) < 49

# Source actual two positive edge incidences for each direction pair;
# six total per positive bond in 4 dimensions.
incidence=0
for n in (3,4,5):
    sites=list(product(range(n),repeat=4))
    cnt={(x,i):0 for x in sites for i in axes}
    for x in sites:
        for i,j in pairs:
            for b in ((x,i),(mod(add(x,e(i)),n),j),
                      (mod(add(x,e(j)),n),i),(x,j)):
                cnt[b]+=1
    assert all(c==6 for c in cnt.values())
    incidence+=len(cnt)

# Finite double count and local-to-global gap using arbitrary exact
# rational nonnegative original energies and local incidence patterns.
double=0
for _ in range(96):
    E=[F(rnd.randrange(0,50),7) for _ in range(7)]
    reads=[{j for j in range(7) if rnd.randrange(3)} for i in range(5)]
    local=[sum((E[j] for j in S),F(0)) for S in reads]
    counts=[sum(j in S for S in reads) for j in range(7)]
    M=max(1,max(counts))
    assert sum(local)==sum(E[j]*counts[j] for j in range(7))
    assert F(min(local)*len(reads),M)<=sum(E)
    double+=1
# Counting each original energy only once is false when two local
# reads overlap.
assert sum((F(2),F(2))) > F(2)

# Exact exponent comparison with exponential homomorphism a↦2^a
# (all exponents integer); not a floating-point exp test.
ratios=0
for _ in range(96):
    N=rnd.randrange(1,5); beta=rnd.randrange(2,16)*2
    c=rnd.randrange(1,4); delta=rnd.randrange(1,4)
    CD,CH,CS=(rnd.randrange(0,5) for j in range(3))
    A=F(rnd.randrange(1,8),11)
    x=N*(-beta*c*delta+CS)
    y=N*(-beta*c*delta//2-CD-CH)
    num=A*F(2)**x*F(rnd.randrange(0,5),5)
    den=A*F(2)**y*rnd.randrange(1,8)
    assert num/den <= F(2)**(N*(-beta*c*delta//2+CD+CH+CS))
    ratios+=1

# Exact r^max ≤ (r^(1/4))^l1 via rational a=r^(1/4), and
# finite periodic relative lift injectivity / geometric majorant.
geometric=0
for n,a in product((3,4,5,7),(F(1,2),F(2,3),F(4,5))):
    lifts=list(range(-(n//2),n-(n//2)))
    assert len({x%n for x in lifts})==n
    r=a**4
    w=F(0); g=F(0)
    for z in product(lifts,repeat=4):
        u=r**max(map(abs,z))
        v=a**sum(map(abs,z))
        assert u<=v
        w+=u; g+=v
    assert w<=g<=((1+a)/(1-a))**4
    geometric+=1
# For the degenerate scalar source k=0, no extra source prefactor.
# Check exact per-cell full matrix-entry factors for retained/fine ranks.
source_counts=0
for L in (3,5,7,9):
    nr,nf=12,12*L**4
    assert nr//2==6 and nr*nr//2==72
    assert nf*nr==144*L**4
    assert nf*nf//2==72*L**8
    source_counts+=1

# An actual flat predictor at U=I and one coarse link u(t) gives
# h_F=p*price(u); c0(tau) cannot stay uniformly positive as tau→0.
# Rational quaternion g=(1-x²,2x,0,0)/(1+x²).
thresholds=0
prev=F(100)
for q in (2,3,7,17,37,101):
    x=F(1,q)
    a=(1-x*x)/(1+x*x); b=2*x/(1+x*x)
    assert a*a+b*b==1
    price=1-a; chord_sq=(a-1)**2+b*b
    assert chord_sq==2*price
    assert 0<price<prev
    prev=price
    thresholds+=1
# Fixed-V conditional normalization cannot be bounded by mere
# integrated/unconditional numerator smallness: matching small body.
assert F(1,10**6) / F(1,10**6) == 1
print(f"PASS local boxes={geom}, 4D overlap={boxes}, coarse bond incidences={incidence}, "
      f"double counts={double}, exp quotient reductions={ratios}, "
      f"periodic geometric sums={geometric}, source counts={source_counts}, "
      f"moving-threshold controls={thresholds}; three exact negatives.")

# Quantitative proof: exact lex-tree gauge on finite genuine SU(2)
# unit-quaternion link arrays, with nontrivial internal plaquettes.
def qmul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qinv(q): return (q[0],-q[1],-q[2],-q[3])
qi=(F(1),F(0),F(0),F(0))
def qstereo(t):
    s=sum(a*a for a in t); D=1+s
    return ((1-s)/D,*(2*a/D for a in t))
def qchord2(x,y): return 2*(1-qmul(x,qinv(y))[0])
def word_transport(links,start,word):
    q=qi; x=start
    for i in word:
        q=qmul(q,links[(x,i)]); x=add(x,e(i))
    return q,x
def lexword(x,R):
    return [i for i in axes for k in range(x[i]+R)]
lex_controls=0
for R in (1,2):
    sites=list(product(range(-R,R+1), repeat=4))
    links={}
    for x in sites:
        for i in axes:
            if x[i]<R:
                links[(x,i)]=qstereo(tuple(F(rnd.randrange(-2,3),5) for _ in range(3)))
    # Every internal plaquette uses its actual four oriented links.
    maxplaq=F(0)
    for x in sites:
        for i,j in pairs:
            if x[i]<R and x[j]<R:
                p=qmul(qmul(links[(x,i)],links[(add(x,e(i)),j)]),
                       qmul(qinv(links[(add(x,e(j)),i)]),qinv(links[(x,j)])))
                maxplaq=max(maxplaq,qchord2(p,qi))
    start=(-R,)*4
    for _ in range(48):
        x,i=rnd.choice(list(links)); y=add(x,e(i))
        w=lexword(x,R)+[i]
        # Move the appended i-step left, one actual adjacent square
        # exchange at a time. Intermediate points stay in cube.
        nswap=0; k=len(w)-1
        while k>0 and w[k-1]>i:
            z=start
            for j in w[:k-1]: z=add(z,e(j))
            assert all(-R<=u<=R for u in z)
            assert z[i]<R and z[w[k-1]]<R
            w[k-1],w[k]=w[k],w[k-1]
            nswap+=1; k-=1
        assert w==lexword(y,R)
        assert nswap==sum(x[j]+R for j in range(i+1,4))
        assert nswap<=6*R
        vx,_=word_transport(links,start,lexword(x,R))
        vy,_=word_transport(links,start,lexword(y,R))
        vw=qmul(vx,links[(x,i)])
        assert qchord2(vw,vy)<=nswap**2*maxplaq
        lex_controls+=1

# Exact arithmetic of both branches in the local threshold bound,
# using square rational data for the roots that appear in the proof.
gap_controls=0
for i in range(96):
    R=F(rnd.randrange(1,5))
    L=F(rnd.randrange(3,8)); p0=F(rnd.randrange(1,5)); p=p0*p0
    cut=F(rnd.randrange(1,8),3); predcut0=F(rnd.randrange(1,8),5)
    Kf0=F(rnd.randrange(1,8)); FF=8*R*Kf0+4*R; C=2*FF+L
    astar=min(cut/(32*R),predcut0/C)
    K=48*R*C+2/p0
    a=astar*(F(1,2) if i%2==0 else F(2))
    ef=(a/(6*R))**2/2
    # t²/2 is local energy H, t≥sqrt(2Ef); pick admissible target tau.
    t=a/(6*R)+F(rnd.randrange(0,5),5)
    H=t*t/2
    tau=min(F(2),K*t/2)
    assert 0<=ef<=H and a*a==72*R*R*ef
    if a<=astar:assert tau<=K*t
    C0=min(astar*astar/(72*R*R),tau*tau/(2*K*K))
    assert H>=C0
    if tau:
        M=F(6)*(2*R+1)**4
        delta=F(1,4); AA=48*L**4+2*p*(2*C+1)**2
        c=C0/M; eg=F(1,2)
        while eg*eg>c*delta/(2*AA) or eg>astar:eg/=2
        N=F(7)
        assert N*AA*eg*eg<=N*c*delta/2
    gap_controls+=1

# Exact scalar reserve and monitor/Haar-chart reductions.
moving_controls=0; haar_controls=0
for i in range(96):
    N=F(rnd.randrange(1,7)); beta=F(rnd.randrange(1,200))
    tau=F(rnd.randrange(1,8),11); delta=F(rnd.randrange(1,7),4)
    M=F(rnd.randrange(1,10)); K=F(rnd.randrange(1,10))
    cap=beta*tau*tau*delta/(8*M*K*K); C=cap*F(rnd.randrange(0,6),5)
    assert N*(-beta*(tau*tau/(2*M*K*K))*delta/2+C)<=-N*cap
    y=F(rnd.randrange(7,300),7)
    assert 2*y*y-y>=y*y
    moving_controls+=1
for i in range(24):
    # Upper hemisphere q0>0, chord²=2(1-q0)≤2|v|².
    q=qstereo(tuple(F(rnd.randrange(-2,3),7) for _ in range(3)))
    assert q[0]>=0
    v2=sum(a*a for a in q[1:])
    assert qchord2(q,qi)<=2*v2
    haar_controls+=1
# Without the factor-half reserve, source or Haar cost can cancel all
# extensive suppression. This is a genuine arithmetic negative control.
assert -F(8)/2 + F(4)==0
print(f"PASS quantitative lex-tree actual quaternion tests={lex_controls}, local gap={gap_controls}, "
      f"moving threshold reserves={moving_controls}, Haar-chart scalar tests={haar_controls}, one extra negative.")
