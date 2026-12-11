"""Independent R140 Ward referee fixtures, finite exact rationals; no Wilson spectral inference."""
from pathlib import Path
from hashlib import sha1
import sympy as s
from itertools import product
M=s.Matrix; E=s.eye; kr=s.kronecker_product; diag=s.diag; I=s.I; R=s.Rational
here=Path(__file__).resolve().parent
roots=[here,here.parent,here.parent/'r140_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203']
def pin(name,oid):
    ns=[a/name for a in roots]+[here.parent/'r107_research'/name]+[p for p in (here.parent/'r140_leads/replay_repo').rglob(name)]
    if here.name=='november_d06_rotation_recovery_20261203':
        ns += [p for p in here.parents[1].rglob(name)]
    assert any(sha1(b'blob '+str(len(b:=p.read_bytes())).encode()+b'\0'+b).hexdigest()==oid for p in ns if p.is_file()),name
for src,oid in {
'all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
'charged_gram136.md':'e6219c249cee8ee7da9c8d82ed39b19a4d770c14',
'charged_mesoscopic137.md':'891d0baf63845a5d838e544841233a2fbc67d139',
'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
'haar_adjoint137.md':'ea0670ef6363301d62c3a91a702c910cb1134296',
'lift_mgf_candidate.md':'e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4',
'center_force139.md':'1f3cf7977edfb10b4c7945e0c593eaf563a58fca'}.items():pin(src,oid)
# Native real SO(3) adjoint shifts (a tiny periodic one-site fixture; not a fixed-P large torus).
ex=M([[0,0,0],[0,0,-1],[0,1,0]])
Ts=[M([[1,0,0],[0,0,-1],[0,1,0]]),M([[0,1,0],[-1,0,0],[0,0,1]]),M([[R(3,5),0,R(4,5)],[0,1,0],[-R(4,5),0,R(3,5)]])]
assert all(t.T*t==E(3) and t.det()==1 for t in Ts)
ep=M([[0,1],[-1,0]]);sig=[M([[0,1],[1,0]]),M([[0,-I],[I,0]]),diag(1,-1)]
S=[I*ep*t for t in sig];k=R(1,12);r=2*k
def zsum(it,n):return sum(it,s.zeros(n))
B=E(3)-k*zsum((t+t.T for t in Ts),3); G=B.inv()
A=k*zsum((kr(z,t-t.T) for z,t in zip(S,Ts)),6)
Bp=-k*(ex*Ts[2]+(ex*Ts[2]).T)
Ap=k*kr(S[2],ex*Ts[2]-(ex*Ts[2]).T)
assert B*Bp!=Bp*B and A.T==-A and A.H!=-A and Ap.T==-Ap
b=kr(E(2),B);g=kr(E(2),G)
h=[kr(z,E(3)) for z in S]; ops=[kr(E(2),t) for t in Ts]
def adjCAR(C,D):
    """Coefficient pairs of a row map C1 d† + C2 d; CAR against adjoint rows of D."""
    return C[0]*g.T*D[0].H+C[1]*g*D[1].H
O=(b-r*E(6),-A)
Od=(O[1].conjugate(),O[0].conjugate())
assert adjCAR(O,O)==(b-2*r*E(6)+r*r*g+A*g*A.H)
assert adjCAR(Od,Od)==adjCAR(O,O).conjugate()
# If the complex antisymmetric A is incorrectly identified with a real skew matrix the hole sum changes.
assert A*g*A.T!=A*g*A.H
for si in h:
    assert adjCAR((E(6),si),(E(6),-si))==s.zeros(6)
    assert adjCAR((E(6),si),(E(6),si))==2*g
    assert adjCAR((E(6),si),(E(6),-h[(h.index(si)+1)%3]))!=s.zeros(6)
assert E(6)*(1-r)-k*zsum((t+t.T for t in ops),6)==O[0]
assert -k*zsum(((t-t.T)*u for t,u in zip(ops,h)),6)==O[1]
assert -k*kr(E(2),ex*Ts[2]+(ex*Ts[2]).T)==kr(E(2),Bp)
assert -k*kr(E(2),ex*Ts[2]-(ex*Ts[2]).T)*h[2]==-Ap
# Exterior-independent direct sum over all oriented length <=4 words: exact finite adjoint path price,
# ordered products and complex spin prefactors on both terminal anisotropic hops.
X=E(3)-B; legs=[t for q in Ts for t in (q,q.T)]; hc=s.zeros(3)
for n in range(5):
    wordSum=s.zeros(3)
    for word in product(legs,repeat=n):
        path=E(3)
        for t in word:path=path*t
        wordSum+=path
    assert k**n*wordSum==X**n
    hc+=X**n
assert G-hc==X**5*G
# Full two-clock crossed anticommutator is not generally zero under insertion of a positive transfer.
a=M([[0,1],[0,0]]); aa=kr(a,E(2)); bb=kr(diag(1,-1),a); xiP=aa.T+aa;xiM=aa.T-aa; T=3*E(4)+aa.T*bb+bb.T*aa
assert xiP*xiM.H+xiM.H*xiP==s.zeros(4)
assert xiP*T*xiM.H+xiM.H*T*xiP!=s.zeros(4)
# Non-diagonal positive selfadjoint T, non-selfadjoint BOTH O and O†, clock factors and orientation.
U=M([[2,1,0],[1,3,1],[0,1,4]]);F=M([[1,0,2*I],[2,1,0],[0,-1,I]])
def com(a,b):return a*b-b*a
for n in range(4):
    H=U**n; f=F.H
    d=com(F,com(H,f))+com(f,com(H,F))
    z=F*f+f*F
    assert (2*(F*H*f+f*H*F)-z*H-H*z-d).applyfunc(s.simplify)==s.zeros(3)
    if n>0:assert d!=s.zeros(3)
print('8 pinned sources; native six-row adjoint Wilson plus/backward and complex spin CAR; 1555 noncommuting ordered words; distinct-clock countercontrol; 4 exact double-commutator identities.')
for i in range(3):
    for j in range(3):assert (S[i]*S[j].H).trace()==2*(i==j)
# Genuine based lattice connection with site-dependent SO(3) rotations, and cubical filling
# witness. Use order n^2 swaps, not branching surfaces nor statistical independence.
from random import Random
rng=Random(140)
pos=(0,0,0)
rots=Ts[:2]+[Ts[0].T,Ts[1].T,Ts[0]*Ts[1]]
def step(p,d):
    a=abs(d)-1; q=list(p);q[a]+=1 if d>0 else -1; q=tuple(q)
    lo=p if d>0 else q
    rot=rots[(11*lo[0]+17*lo[1]+3*lo[2]+a)%len(rots)]
    return q, rot if d>0 else rot.T
def wh(word):
    p=pos;U=E(3)
    for w in word:p,Rw=step(p,w);U=U*Rw
    return p,U
nonflat=0
for sample in range(32):
    n=1+sample%5;xs=[rng.choice((1,2,3)) for _ in range(n)]
    word=xs+[-a for a in xs];rng.shuffle(word);p,W=wh(word);assert p==pos
    initial=W; ang2=[];m=0
    # Adjacent different-axis swaps amount to face factors possibly conjugated by path prefix.
    for t in range(len(word)):
        for i in range(len(word)-1):
            if abs(word[i])<=abs(word[i+1]):continue
            a,b=word[i:i+2];p,A=wh(word[:i]);q,C=step(p,a);qq,D=step(q,b)
            q,K=step(p,b);qq2,L=step(q,a);assert qq==qq2
            Fq=C*D*(K*L).T;word[i:i+2]=[b,a]
            pn,WW=wh(word);assert pn==pos and W==A*Fq*A.T*WW
            W=WW;m+=1;ang2.append(6-2*Fq.trace())
    assert W==E(3) and m<=len(word)**2
    assert 6-2*initial.trace()<=m*sum(ang2)
    nonflat+=initial!=E(3)
assert nonflat
# Directed physical p_i strict thermal pricing: normalized N=4,s=1, output j=1, external h=log(2).
# Distinct codomain, full charge trace (not a neutral charged vector), arbitrary complex map.
u=M([1,1,0]);v=M([1,-1,0]);w=M([0,0,1])
Lc=3*(u*u.T)/2+v*v.T/2+2*w*w.T; lam=[2,1];N=4;t=1;Z=sum(x**N for x in lam)
Zc=(Lc**4).trace()
mx=M([[1,I],[0,1],[1,0]]);my=M([[2,0],[I,0],[0,1]])
for a,b in [(mx,my),(my,mx)]:
    # Use squared Frobenius norms as safe explicit upper bounds on squared operator norms.
    a2=(a.H*a).trace();b2=(b.H*b).trace()
    g2=s.expand_complex(s.Abs((a.H*Lc*b)[1,0])**2)/(lam[0]*lam[1])
    lhs=R(lam[0]**N,Z)*g2
    assert lhs**2<=4*(a2*b2)**2*R(Zc,Z)
print('32 exact cubical fillings with original edge order; spin trace direction selection; full 3-state charged trace / 2-state physical p_i mixed fixture in both orders.')
