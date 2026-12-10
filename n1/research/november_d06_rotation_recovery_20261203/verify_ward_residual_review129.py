"""Independent exact checks for R129 coherent Ward, directed trace, and time-average corollary.
Small finite fixtures verify specific identities, not cofinal constants or a signed probability theorem.
Python standard library only. Read pins from a flat proof packet or the named research workspace."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
from random import Random
from math import prod
r=Random(319129)
here=Path(__file__).resolve().parent
pins={
 'ward_far116.md':('r116_research','9dcfa3f04d992cad12cac8b5b1fedf37f29e49bc'),
 'ward_gauge128.md':('r128_research','55de38e35ac8f1ea633fcd4afc45dbee282cc203'),
 'ward_residual129.md':('r129_research','e20bacc705c5302dfc4cd4165ab1fa3275c0736e'),
 'ward_link_eom129.md':('r129_research','3aa553bd9eeb47eeb166b3c7ba95a1879f79b658'),
 'ward_vertex128.md':('r128_research','6c1b1f213dc0521c8c80204fb595b68927b40798'),
 'ward_derivative128.md':('r128_research','29fd77e32ebe8035229eb58c143b4c627640834c'),
 'ward_derivative_review128.md':('r128_research','9b51677f40871fa75e2ebd728cd34b1a6f17f0df'),
 'variance_endpoint_candidate.md':('r96_research','fe2de8ad9142b770af4af3c92f6054351554e8e0'),
 'r101_two_endpoint_green_candidate.md':('r100_research','22de90c822556fdbbd10a4d1c455b3014ed6496c'),
 'endpoint_review.md':('r101_research','644661d3b73efa4b40d6e5758305c2f457800e25'),
 'spectral_stress_candidate.md':('r111_research','9860c490d9bef8ee1f227e0c0df65e2b463c5a9b'),
 'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be'),
 'lift_mgf_candidate.md':('r107_research','e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4'),
}
for name,(folder,h) in pins.items():
 def match(p):
    if not p.is_file():return False
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
 # Older evidence folders use different descriptive spellings. An immutable
 # blob match in this same flat evidence directory is a valid replay input.
 assert any(match(p) for p in [here/name,here.parent/folder/name]) or any(
        match(p) for p in here.glob('*.md')), (name,h)

def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def trans(a):return [list(x) for x in zip(*a)]
def diag(v):return [[x if i==j else 0 for j in range(len(v))] for i,x in enumerate(v)]
def ident(n):return diag([1]*n)
def add(a,b,sg=1):return [[x+sg*y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(k,a):return [[k*x for x in u] for u in a]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def hs2(a):return sum(x*x for u in a for x in u)
def inv(a):
 n=len(a);aug=[list(map(F,u))+ident(n)[i] for i,u in enumerate(a)]
 for i in range(n):
    j=next(j for j in range(i,n) if aug[j][i]);aug[i],aug[j]=aug[j],aug[i]
    z=aug[i][i];aug[i]=[x/z for x in aug[i]]
    for j in range(n):
        if j==i:continue
        z=aug[j][i];aug[j]=[x-z*y for x,y in zip(aug[j],aug[i])]
 return [row[n:] for row in aug]

# Nonnormal finite D=L+K-delta; compare folded inverse and exact exponential
# conjugation with rational e^phi, without commuting the forms across G.
form=0
for n in (3,4,5):
 for h in (F(1,7),F(1,12)):
    for cyc in range(3):
        B=add([[int(j==(i+1)%n)*(-1 if i==n-1 else 1) for j in range(n)] for i in range(n)],ident(n),-1)
        W=scale(F(1,2),mm(trans(B),B));K=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):K[i][j]=F(r.randrange(-4,5),9);K[j][i]=-K[i][j]
        L=add(W,scale(h,ident(n)));delta=2*h
        D=add(add(L,K),scale(delta,ident(n)),-1);G=inv(D);U=inv(add(D,scale(delta,ident(n))))
        assert G==add(add(U,scale(delta,mm(U,U))),scale(delta**2,mm(mm(U,G),U)))
        I=ident(n);Linv=inv(L);M=add(L,K)
        # Exact contraction certificate: M^*L^-1M-L=K^*L^-1K.
        assert add(mm(mm(trans(M),Linv),M),L,-1)==mm(mm(trans(K),Linv),K)
        w=[(1+h/20)**min(i,n-i) for i in range(n)]
        Q=diag(w);Qi=inv(Q);Gphi=mm(mm(Q,G),Qi)
        E=add(mm(mm(Q,D),Qi),D,-1)
        assert Gphi==inv(add(D,E))
        assert Gphi==mm(inv(add(I,mm(G,E))),G)
        for x in range(n):
            for y in range(n):assert Gphi[y][x]==w[y]*G[y][x]/w[x]
        form+=1

# Matrix-block same-history spectral pullback: P_s H^-1 and Y=H F_z-E_z
# including +/- and repeated bands, nontrivial root unitaries. Cross-band terms
# are not added as independent random variables.
rotate=[[F(3,5),F(4,5),0,0],[F(-4,5),F(3,5),0,0],[0,0,F(5,13),F(12,13)],[0,0,F(-12,13),F(5,13)]]
def conj(A):return mm(mm(rotate,A),trans(rotate))
green=0
for beta in (4,8,32):
 ls=[F(1,beta),F(-1,beta),F(1,2),F(-3,4)]
 H=conj(diag(ls));Hi=inv(H)
 for z in range(4):
    E=trans([[int(i==z) for i in range(4)]])
    for b in (1,2,3):
        Fz=trans([[F((i-z)*b,5) for i in range(4)]])
        Y=add(mm(H,Fz),E,-1)
        terms=[[F(0)] for i in range(4)]
        for s,t in ((F(1,beta),F(2,beta)),(F(1,2),F(1))):
            P=conj(diag([int(s<=abs(x)<t) for x in ls]))
            A=mm(mm(P,Hi),mm(P,Y))
            terms=add(terms,A)
            for u in range(4):
                assert A[u][0]**2*s*s <= sum(x*x for x in P[u])*hs2(mm(P,Y))
        assert add(mm(Hi,E),Fz,-1)==scale(-1,terms)
        green+=1
assert F(1,3)+F(1,15)==F(2,5) and F(2,5)+F(1,10)==F(1,2)

# Actual SU(2) quaternion transports for comparing a covariant Ward single
# ad(F) coefficient with its scalar free-color column: exact ordered trace
# after closing the short path against a different root-coordinate path.
def mul(q,p):
 w,x,y,z=q;W,X,Y,Z=p
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qi(q):return (q[0],-q[1],-q[2],-q[3])
def adj(q):
 return trans([list(mul(mul(q,(0,)+tuple(int(i==j) for j in range(3))),qi(q))[1:]) for i in range(3)])
def ad(v):
 x,y,z=v;return [[0,-2*z,2*y],[2*z,0,-2*x],[-2*y,2*x,0]]
pal=[(1,0,0,0),(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(7,25),0,0,F(24,25)),(F(1,2),)*4]
N=4;points=list(product(range(N),repeat=3));U={(x,i):r.choice(pal) for x in points for i in range(3)}
def step(x,i,h):return tuple((v+h)%N if j==i else v for j,v in enumerate(x))
def path(x,ds):
 q=(1,0,0,0);sig=1
 for i,h in ds:
    y=step(x,i,h);e=U[x,i] if h==1 else qi(U[y,i])
    if x[i]+h not in range(N):sig=-sig
    q=mul(q,e);x=y
 return q,x,sig
loop=nonzero=seam=0
from itertools import permutations
for x,order in product(points,permutations(range(3))):
 dirs=[(i,1) for i in order]
 a,x1,t1=path(x,dirs[:1]);b,end,t2=path(x1,dirs[1:])
 c,end1,t3=path(x,[(i,1) for i in range(3)])
 assert end1==end and t1*t2==t3
 f_p,_,_=path(x1,[(0,1),(1,1),(0,-1),(1,-1)])
 L=ad(f_p[1:]);A,B,C=adj(a),adj(b),adj(qi(c))
 OL=mm(mm(B,C),A)
 lhs=tr(mm(mm(mm(A,L),B),C))
 diff=add(OL,ident(3),-1)
 assert tr(L)==0 and lhs==tr(mm(L,diff))
 assert lhs**2<=hs2(L)*hs2(diff)
 assert mm(OL,trans(OL))==ident(3)
 nonzero+=lhs!=0;loop+=1;seam+=t3==-1
assert nonzero and seam

# Positive exact single-field majorants with correlated endpoint scores.
# Translation averaging must precede charging the far endpoint. Fixed
# offsets from the original two vertex blocks need not coincide.
rows=0;n=9;a=F(11,10)
d=lambda x,y:min((x-y)%n,(y-x)%n)
for k in range(4):
 X=[F(r.randint(0,4),7) for _ in range(n)]
 G=[[F(r.randint(-5,5),1+d(i,j)) for j in range(n)] for i in range(n)]
 bound=max(max(sum(a**d(i,j)*G[i][j]**2 for j in range(n)) for i in range(n)),
           max(sum(a**d(i,j)*G[i][j]**2 for i in range(n)) for j in range(n)))
 for dx,dy,ax,ay in product((-1,0,1),repeat=4):
    lhs=sum(a**d(i,j)*X[i]*X[j]*abs(G[(i+dx)%n][(j+dy)%n]*G[(j+ax)%n][(i+ay)%n]) for i,j in product(range(n),repeat=2))/n
    price=(a**(abs(dx)+abs(dy))+a**(abs(ax)+abs(ay)))/2
    rhs=bound*price*sum(z*z for z in X)/n
    assert lhs<=rhs;rows+=1

# Directed positive reflected passage for NON-selfadjoint S, multiple momentum
# fibers incl degeneracies and unequal reverse amplitudes. Explicitly compute
# actual finite trace with pads d=2, both arcs, and Parseval via character
# selection; time-average tests retain lags in denominator.
spectral=0
for N in (16,24):
 vals=[F(1),F(1),F(3,4),F(2,3),F(1,4)]
 mom=[0,2,3,0,1];n=len(vals);dt=2;Z=sum(x**N for x in vals)
 A=[[F(r.randrange(-5,6),5) for j in range(n)] for i in range(n)]
 D=diag(vals);S=mm(mm(D,A),D)
 for t0,L in ((3,2),(4,3),(5,2)):
    Cs=[]
    for t in range(t0,t0+L):
        Ctr=tr(mm(mm(mm(diag([v**(N-t-dt) for v in vals]),trans(S)),diag([v**(t-dt) for v in vals])),S))/Z
        arcs=sum(vals[i]**(N-t)*vals[j]**t*A[j][i]**2 for i,j in product(range(n),repeat=2))/Z
        # Each offdiagonal satisfies |A_p,ji|^2 = 4 |A_ji|^2
        # at one character p and zero at the three others.
        Cfourier=sum(sum(4*vals[i]**(N-t)*vals[j]**t*A[j][i]**2 for i,j in product(range(n),repeat=2) if (mom[j]-mom[i])%4==p) for p in range(4))/(4*Z)
        assert Ctr==arcs==Cfourier and Ctr>=0
        Cs.append(Ctr)
    for cutoff in (F(1,2),F(2,3),F(3,4),F(1)):
        M=sum(vals[i]**N*A[j][i]**2 for i,j in product(range(n),repeat=2) if cutoff<=vals[j]/vals[i]<=1)/Z
        # Full directed trace, no doubling unequal reverse amplitudes or
        # duplicated tie branch; e^{-g}=cutoff.
        assert M*(cutoff**(t0+L-1))<=sum(Cs)/L
        spectral+=1
print(f'PASS {len(pins)} frozen pins; {form} nonnormal form/resolvent and weighted conjugation certificates, {green} common-root spectral identities, {loop} contractible actual SU(2) color trace comparisons ({nonzero} nonzero, {seam} AP-crossing paths), {rows} translated correlated endpoint weighted row tests, {spectral} directed two-arc finite-time-average and Parseval band prices.')

# Second lane: independent original Haar-link divergence, no symbolic output
# from the candidate checker. In each individual original rational quaternion
# leaf differentiate the actual positive or negative occurrences of e. The
# left generator e_a/2 is dual to the component f^a=2 Im f_a.
from functools import lru_cache
zeroq=(0,)*4;oneq=(1,0,0,0)
def plusq(a,b):return tuple(x+y for x,y in zip(a,b))
def sq(k,q):return tuple(k*x for x in q)
def negq(q):return sq(-1,q)
def dotq(a,b):return 4*sum(x*y for x,y in zip(a[1:],b[1:]))
N=4
W4={(x,i):r.choice(pal) for x in product(range(4),repeat=4) for i in range(4)}
def ppword(nu,rho):return ((nu,1),(rho,1),(nu,-1),(rho,-1))
@lru_cache(maxsize=None)
def wd(x,seq,target=None,a=None):
 q=oneq;o=zeroq
 if a is not None:g=tuple(F(j==a,2) for j in range(4))
 for i,h in seq:
    z=step(x,i,h);edge=(x if h==1 else z,i);v=W4[edge] if h==1 else qi(W4[edge]);p=zeroq
    if edge==target:p=mul(g,v) if h==1 else negq(mul(v,g))
    o=plusq(mul(q,p),mul(o,v));q=mul(q,v);x=z
 return q,o
# Two closed leaves based at x (transport the preceding plaquette to x).
def leafwords(nu,rho):return (ppword(nu,rho),((nu,-1),)+ppword(nu,rho)+((nu,1),))
def image(z,seqs,pre=(),post=(),edge=None,a=None):
 value=zeroq;der=zeroq
 for s0 in seqs:
    p,p1=wd(z,pre+s0+post,edge,a)
    value=plusq(value,(0,)+p[1:]);der=plusq(der,(0,)+p1[1:])
 return sq(F(1,2),value),sq(F(1,2),der)
@lru_cache(maxsize=None)
def fields(x,nu,rho):
 s0=leafwords(nu,rho);a,_=image(x,s0);ap,_=image(x,s0,((rho,1),),((rho,-1),));am,_=image(x,s0,((rho,-1),),((rho,1),));l=sq(F(1,4),plusq(plusq(ap,am),sq(-2,a)))
 p,_=wd(x,ppword(nu,rho));q,_=wd(x,s0[1]);f=(0,)+p[1:];b=sq(F(1,2),plusq(f,negq((0,)+q[1:])));fc=sq(F(1,2),plusq(a,am));return a,ap,am,l,f,b,fc
@lru_cache(maxsize=None)
def bs(x,rho):
 s=zeroq
 for k1 in range(4):s=plusq(s,fields(x,k1,rho)[5]);
 return s
@lru_cache(maxsize=None)
def bc_raw(x,nu):
 # Independent cube defect via R128 (3): expand as S - central - crossed
 # D_rho A_{nu,k}, then G−YS from the actual curve. A nontrivial check of
 # R128(1),(4) wiring; six-holonomy/chord bound is independently pinned.
 out=0
 for k,rho in product(range(4),repeat=2):
    f=fields(x,k,rho)[4];a=fields(x,nu,rho)[0];b=fields(x,nu,k)[0]
    T=lambda z,d,y:mul(mul(W4[z,d],y),qi(W4[z,d]));Tm=lambda z,d,y:mul(mul(qi(W4[step(z,d,-1),d]),y),W4[step(z,d,-1),d]);
    da=plusq(T(x,k,fields(step(x,k,1),nu,rho)[0]),negq(a));db=plusq(T(x,rho,fields(step(x,rho,1),nu,k)[0]),negq(b));
    nav=sq(F(1,2),plusq(T(x,nu,fields(step(x,nu,1),k,rho)[4]),negq(Tm(x,nu,fields(step(x,nu,-1),k,rho)[4]))));out+=dotq(f,plusq(da,negq(plusq(db,nav))))
 return out
@lru_cache(maxsize=None)
def newcur(x,mu,nu):
 T=lambda y:mul(mul(W4[x,mu],y),qi(W4[x,mu]));xp=step(x,mu,1);q=dotq(plusq(T(fields(xp,nu,mu)[6]),negq(fields(x,nu,mu)[3])),bs(x,mu));
 for rho in range(4):
    q-=dotq(T(fields(xp,nu,rho)[0]),fields(x,mu,rho)[4]);
    if mu==nu:
      for k in range(4):q+=dotq(fields(x,k,rho)[4],T(fields(xp,k,rho)[4]))/4
 return q
haar=siteg=0
for x,nu in product(((0,0,0,0),(1,1,1,1),(3,1,3,2)),range(4)):
 G=ys=0
 for rho in range(4):
    s0=leafwords(nu,rho);der=0
    for a in (1,2,3):
       e=x,rho
       p=image(x,s0,edge=e,a=a)[1][a];pp=image(x,s0,((rho,1),),((rho,-1),),e,a)[1][a];pm=image(x,s0,((rho,-1),),((rho,1),),e,a)[1][a]
       assert pp==pm==0
       der+=(pp+pm-2*p)/2
    assert der==F(3,4)*(wd(x,ppword(nu,rho))[0][0]-wd(step(x,nu,-1),ppword(nu,rho))[0][0]);haar+=1
    y=step(x,rho,-1);b=bs(x,rho);b0=bs(y,rho);u=W4[y,rho];G-=dotq(fields(x,nu,rho)[6],plusq(b,mul(mul(qi(u),b0),u)));ys-=dotq(fields(x,nu,rho)[3],b)+dotq(fields(y,nu,rho)[3],b0)
 assert G-ys==sum(newcur(x,mu,nu)-newcur(step(x,mu,-1),mu,nu) for mu in range(4))+bc_raw(x,nu)/2;siteg+=1

# Undivided compact SU2 IBP with a nontrivial Grassmann pair eta^2=0,
# full joint density w(q)*(1-eta*f(q)), w>0; measure on unit quaternions S^3.
# Work with single monomials for Y generators and w (linearity). In particular
# 1 and the tested even monomial sum to a strictly positive boson weight. Exact
# polynomial Haar integrals, not pointwise vanishing of the Ward score.
from math import factorial
E0=(0,)*4;ei=lambda i:tuple(int(i==j) for j in range(4));xp=lambda *es:tuple(map(sum,zip(*es)))
@lru_cache(maxsize=None)
def integ(m):
 if any(i%2 for i in m):return 0
 n=sum(m)//2
 return F(prod(factorial(i)//(2**(i//2)*factorial(i//2)) for i in m),prod(4+2*j for j in range(n)))
def monX(a,m,shift):
 g=tuple(F(j==a,2) for j in range(4));R=trans([list(mul(g,ei(j))) for j in range(4)]);out=0
 for i in range(4):
    if m[i]==0:continue
    low=tuple(m[j]-int(i==j) for j in range(4));out+=sum(m[i]*R[i][j]*integ(xp(shift,low,ei(j))) for j in range(4))
 return out
ibp=contact=0
for a,k,i,j in product(range(1,4),range(4),range(4),range(4)):
 L=ei(k);f=ei(i);O=ei(j)
 for w in [E0,xp(ei(i),ei(i))]:
    score=-monX(a,w,xp(L,O))-monX(a,L,xp(w,O));contact0=monX(a,O,xp(w,L));assert score==contact0
    top=monX(a,w,xp(L,O,f))+monX(a,L,xp(w,O,f))+monX(a,f,xp(w,L,O));contact1=-monX(a,O,xp(w,L,f));assert top==contact1
    ibp+=2;contact+=int(contact0!=0)+int(contact1!=0)
assert contact>0
print(f'PASS second audit: {haar} actual tangent Haar divergences (3 leaf-derivative placements per Lie direction), {siteg} complete 4D endpoint-averaged original gauge-minus-score identities, {ibp} exact Haar-Berezin IBPs ({contact} nonzero contact readings).')
