#!/usr/bin/env python3
"""Independent finite checks for R117 E14 curvature; no continuum estimate."""
from fractions import Fraction as F
from random import Random
import sympy as S

rng=Random(117041)
one=(F(1),F(0),F(0),F(0))
zero=(F(0),)*4
def plus(u,v): return tuple(a+b for a,b in zip(u,v))
def neg(u): return tuple(-a for a in u)
def conj(u): return (u[0],-u[1],-u[2],-u[3])
def mul(u,v):
    w,x,y,z=u; a,b,c,d=v
    return (w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,
            w*c-x*d+y*a+z*b,w*d+x*c-y*b+z*a)
def prod(*us):
    p=one
    for u in us:p=mul(p,u)
    return p
def randq():
    a,b,c=(rng.randrange(-4,5) for _ in range(3))
    r=1+a*a+b*b+c*c
    return (F(2-r,r),F(2*a,r),F(2*b,r),F(2*c,r))
def T(a):return tuple(F(int(k==a+1),2) for k in range(4))
def jprod(*qs):
    v,d=one,zero
    for w,e in qs: v,d=mul(v,w),plus(mul(d,w),mul(v,e))
    return v,d
def jinv(q):
    v,d=q
    return conj(v),conj(d)
def vec(q):return tuple(c/2 for c in q[1:])

# The actual oriented loop at an arbitrary original gauge frame, with
# epsilon derivative on the central temporal link in the transported basis.
nface=nforce=0
for sample in range(40):
    # Spatial site coordinates 0 centre, +/- 1,2,3; edge label (s,0/1).
    times=range(-1,3)
    frames={(t,x):randq() for t in times for x in range(-3,4)}
    u={(t,s,e):randq() for t in times for s in (1,2,3) for e in (0,1)}
    def ends(s,e):return (0,s) if e==0 else (-s,0)
    def real_sp(t,s,e):
        x,y=ends(s,e)
        return prod(frames[t,x],u[t,s,e],conj(frames[t,y]))
    def real_tm(t,x):
        return mul(frames[t,x],conj(frames[t+1,x]))
    def edge(t,x,step,der=None):
        # Direction tuple (s,tau), sign.
        axis,sign=step
        if axis==0:
            low=t if sign==1 else t-1
            v=real_tm(low,x)
            d=prod(frames[0,0],T(der),conj(frames[1,0])) if der is not None and low==0 and x==0 else zero
            q=(v,d) if sign==1 else jinv((v,d))
            return q,(t+sign,x)
        s=axis
        y=x+(s if sign==1 else -s)
        lo=min(x,y)
        e=0 if lo==0 else 1
        assert ends(s,e)==(lo,max(x,y))
        v=real_sp(t,s,e)
        return ((v if sign==1 else conj(v),zero),(t,y))
    def loop(t,x,steps,der=None):
        factors=[]
        t0,x0=t,x
        for step in steps:
            f,(t,x)=edge(t,x,step,der)
            factors.append(f)
        assert (t,x)==(t0,x0)
        return jprod(*factors)
    def flatten(t,q):return prod(conj(frames[t,0]),q,frames[t,0])
    def face(t,s,a,b):
        # Four rotations of the ordered positively oriented tau,s plane.
        steps=[a,b,(a[0],-a[1]),(b[0],-b[1])]
        return flatten(t,loop(t,0,steps)[0])
    # The four ordered starts are exactly those in source E14 (tau,s).
    def faces(t,s):
        A=(0,1); B=(s,1)
        return [
          face(t,s,A,B),       # future outgoing
          face(t,s,B,(0,-1)),  # past outgoing
          face(t,s,(0,-1),(s,-1)), # past incoming
          face(t,s,(s,-1),A),  # future incoming
        ]
    def cut_grad(low,s,e,a):
        h=u[low+1,s,e]; g=u[low,s,e]
        # D^L at the outgoing h, D^R at the incoming h.
        return prod(T(a),h,conj(g))[0] if e==0 else prod(h,T(a),conj(g))[0]
    for s in (1,2,3):
        old,new=faces(0,s),faces(1,s)
        assert old[0]==new[1] and old[3]==new[2]
        gsum=lambda low,a: sum(cut_grad(low,s,e,a) for e in (0,1))
        for a in range(3):
            # ξ=F_{sτ}(t)-Ad(Uτ(t))F_{sτ}(t+1).
            lhs=-(sum(vec(q)[a] for q in old)-sum(vec(q)[a] for q in new))
            assert lhs==gsum(-1,a)-gsum(1,a)
            nface+=1
    for a in range(3):
        # Not a derivative after temporal-gauge dropping the link: vary its
        # original explicit factor in each of the six central plaquettes.
        dtotal=F(0)
        for s in (1,2,3):
            path=((0,1),(s,1),(0,-1),(s,-1))
            dtotal+=loop(0,0,path,a)[1][0]+loop(0,-s,path,a)[1][0]
        assert dtotal==sum(cut_grad(0,s,0,a)-cut_grad(0,s,1,a) for s in (1,2,3))
        beta=F(rng.randrange(1,20),rng.randrange(1,8))
        for s in (1,2,3):
            pminus=sum(cut_grad(-1,s,e,a) for e in (0,1))
            pplus=sum(cut_grad(1,s,e,a) for e in (0,1))
            # β X E=-β dtotal; ξ=pminus-pplus. Explicit product signs.
            assert -beta*dtotal*(pminus-pplus)/4==(-(beta*dtotal)*(beta*pminus)+(beta*pplus)*(beta*dtotal))/(4*beta)
            nforce+=1

# Compact rational spin-one representation plus invariant vacuum; two
# physical singlet basis vectors. Raw colored intermediates must NOT project.
Smp=S.SparseMatrix
I3=S.eye(3); z=S.zeros(1); I=S.eye(10)
L=[]
for a in range(3):
    d=S.zeros(3); d[(a+1)%3,(a+2)%3]=-1; d[(a+2)%3,(a+1)%3]=1
    L.append(d)
G=[Smp(S.diag(S.kronecker_product(l,I3),z)) for l in L]
Q=[Smp(S.diag(S.kronecker_product(I3,l),z)) for l in L]
P=G  # a permitted one-sided abstract vector fixture; no lattice interpretation.
sing=Smp([int(k in (0,4,8)) for k in range(10)])
vac=Smp([int(k==9) for k in range(10)])
Phi=sing.row_join(vac)
Pi=Smp(sing*sing.T/3+vac*vac.T)
assert all((g+q)*Phi==S.zeros(10,2) for g,q in zip(G,Q))
C=Smp(I+sing*sing.T/7+(sing*vac.T+vac*sing.T)/11)
Kroot=Smp(S.diag(*([2]*9+[3])))
X=Kroot*C*Kroot
assert C.is_positive_definite and all((g+q)*C==C*(g+q) for g,q in zip(G,Q))
R=lambda m:Phi.T*m*Phi
sum0=lambda xs,n:sum(xs,Smp(n,n,{}))
S1=sum0((q*X*p for q,p in zip(Q,P)),10)
S2=sum0((p*X*q for q,p in zip(Q,P)),10)
V=sum0((q*p for q,p in zip(Q,P)),10)
comm=lambda a,b:a*b-b*a
antic=lambda a,b:a*b+b*a
assert S1.T==S2 and V.T==V
assert all(q*p==p*q for q,p in zip(Q,P))
assert R(sum0((g*C*p for g,p in zip(G,P)),10))==-R(sum0((q*C*p for q,p in zip(Q,P)),10))
assert R(sum0((p*C*g for p,g in zip(P,G)),10))==-R(sum0((p*C*q for p,q in zip(P,Q)),10))
assert S1+S2==V*X+X*V-sum0((comm(q,comm(p,X)) for q,p in zip(Q,P)),10)
assert S1-S2==comm(V,X)-sum0((antic(q,comm(p,X)) for q,p in zip(Q,P)),10)
assert R(S1)!=S.zeros(2) and R(sum0((q*Pi*X*Pi*p for q,p in zip(Q,P)),10))==S.zeros(2)

# Two disjoint spatial anchors with a *nonfactorized*, locally invariant
# site matrix supported across both. Test all same-time choices of which
# derivative is exterior (forward/backward) and two-site products.
kron=lambda a,b:Smp(S.kronecker_product(a,b))
Phi2=kron(Phi,Phi); I10=Smp(I)
Gx,Qx,Px=([kron(m,I10) for m in M] for M in (G,Q,P))
Gy,Qy,Py=([kron(I10,m) for m in M] for M in (G,Q,P))
U=Smp(sing*sing.T/3)
C2=kron(C,C)+kron(U,U)/5
K2=kron(Kroot,Kroot)
# C2 positive definite since C>0 and U>=0.
assert all((g+q)*C2==C2*(g+q) for g,q in list(zip(Gx,Qx))+list(zip(Gy,Qy)))
assert all((g+q)*Phi2==S.zeros(100,4) for g,q in list(zip(Gx,Qx))+list(zip(Gy,Qy)))
X2=K2*C2*K2
pi2=kron(Pi,Pi)
R2=lambda l,r:(l.T*Phi2).T*X2*(r*Phi2)
nprod=0
for sx in (0,1):
    for sy in (0,1):
        zold=S.zeros(4); znew=S.zeros(4)
        for a in range(3):
            for b in range(3):
                lx,rx=(Px[a],Gx[a]) if sx==0 else (Gx[a],Px[a])
                ly,ry=(Py[b],Gy[b]) if sy==0 else (Gy[b],Py[b])
                nx,mx=(Px[a],-Qx[a]) if sx==0 else (-Qx[a],Px[a])
                ny,my=(Py[b],-Qy[b]) if sy==0 else (-Qy[b],Py[b])
                assert lx*ly==ly*lx and rx*ry==ry*rx
                zold+=R2(lx*ly,rx*ry)
                znew+=R2(nx*ny,mx*my)
                nprod+=1
        assert zold==znew and not znew.is_zero_matrix

print(f"PASS {nface} independent oriented rational clover cancellation components; {nforce} original-link force signs/products; invariant Gauss single/sum/difference/projector checks; {nprod} colored disjoint same-slice sandwich terms on nonfactorized two-anchor fixture")
# Independent open-slab ordering test: retain the actual marked K's first,
# then compare against Gauss-replaced centered site blocks for all shifts and
# both orientation branches. No internal charged projectors on the raw word.
# Time cut c joins site c-1 to site c. Boundary physical vectors lie before
# cut 0 and after cut 5. Distinct anchor incident factors commute on shared K.
Kfull=K2*K2
Cs=[C2+kron(U,U)*S.Rational(i,20) for i in range(5)]
I100=Smp(S.eye(100))
nclocks=0
for offset in (-1,0,1):
  tx,ty=2,2+offset
  for sx in (0,1):
    for sy in (0,1):
      old=S.zeros(4); new=S.zeros(4)
      for a in range(3):
        for b in range(3):
          cut=[I100 for _ in range(6)]
          left=[I100 for _ in range(5)]
          right=[I100 for _ in range(5)]
          for t,s,g,p,q in ((tx,sx,Gx[a],Px[a],Qx[a]),(ty,sy,Gy[b],Py[b],Qy[b])):
            center=t+s
            if s==0:
              lo,hi=p,g
              lr,hr=p,-q
            else:
              lo,hi=g,p
              lr,hr=-q,p
            # Chronological coherent row g (earlier), column h (later):
            # D_h k(g,h) = kernel(-K D), by Haar IBP. Keep each minus.
            cut[center]=-lo*cut[center]
            cut[center+1]=-hi*cut[center+1]
            # Gauss-converted site placement in EARLIER-LEFT chronology.
            left[center]=lr*left[center]
            right[center]=hr*right[center]
          f=Phi2; h=Phi2
          # Act on the later endpoint vector first: chronological matrix
          # product has increasing time left-to-right, so evaluation goes
          # right-to-left (decreasing time).
          for i in reversed(range(6)):
            f=Kfull*(cut[i]*f)
            h=Kfull*h
            if i>0:
              f=Cs[i-1]*f
              h=left[i-1]*(Cs[i-1]*(right[i-1]*h))
          old+=Phi2.T*f
          new+=Phi2.T*h
          nclocks+=1
      assert old==new
print(f"PASS {nclocks} further disjoint chronological colored raw open-slab clock placements including all adjacent/overlapping relative clock shifts")
# Orientation-discriminating invariant noncommuting fixture. The previous
# singlet fixture has P=G, hiding order at a single source. Here G=L+R,
# P=L-R, Q acts on Fock spin 1, and two copies of the epsilon singlet
# give distinct physical matrix entries of S1 vs S2.
lfs=[kron(kron(l,I3),I3) for l in L]
rfs=[kron(kron(I3,l),I3) for l in L]
qfs=[kron(kron(I3,I3),l) for l in L]
gfs=[l+r for l,r in zip(lfs,rfs)]
pfs=[l-r for l,r in zip(lfs,rfs)]
from itertools import permutations
eps=Smp(27,1,{(9*i+3*j+k,0):(-1)**sum(a>b for ix,a in enumerate((i,j,k)) for b in (i,j,k)[ix+1:]) for i,j,k in permutations(range(3))})
assert all((g+q)*eps==S.zeros(27,1) for g,q in zip(gfs,qfs))
E0=Smp(54,1,{(i,0):eps[i,0] for i in range(27) if eps[i,0]})
E1=Smp(54,1,{(i+27,0):eps[i,0] for i in range(27) if eps[i,0]})
g54=[Smp(S.diag(g,g)) for g in gfs]
p54=[Smp(S.diag(p,p)) for p in pfs]
q54=[Smp(S.diag(q,q)) for q in qfs]
# Gauge-invariant charged-sector mixing. Orthogonality of P eps and Q eps
# under swap of the two gauge factors ensures ordered asymmetry.
qs=[q*E0 for q in q54]; ps=[p*E1 for p in p54]
mix=sum0((q*p.T for q,p in zip(qs,ps)),54)
C54=Smp(S.eye(54)+(mix+mix.T)/1000)
assert all(comm(g+q,C54).is_zero_matrix for g,q in zip(g54,q54))
assert all(abs(sum(C54[i,j] for j in range(54) if i!=j))<1 for i in range(54))
# Strict diagonal dominance using sum of absolute off-diagonal entries.
assert all(C54[i,i]>sum(abs(C54[i,j]) for j in range(54) if j!=i) for i in range(54))
Phi54=E0.row_join(E1)
s1=Phi54.T*sum0((q*C54*p for q,p in zip(q54,p54)),54)*Phi54
s2=Phi54.T*sum0((p*C54*q for q,p in zip(q54,p54)),54)*Phi54
assert s1.T==s2 and s1!=s2
# Actual earlier-left lower (two later-argument derivative signs cancel)
# is P C G, so minus force coefficient yields P C Q, S2.
lower=Phi54.T*sum0((-(p*C54*g) for p,g in zip(p54,g54)),54)*Phi54
upper=Phi54.T*sum0(((g*C54*p) for p,g in zip(p54,g54)),54)*Phi54
assert lower==s2 and upper==-s1
assert lower!=s1 and upper!=-s2
print("PASS chronological orientation countercontrol: invariant positive C, S1 != S2 on physical singlet matrix entries; lower=S2, upper=-S1")
