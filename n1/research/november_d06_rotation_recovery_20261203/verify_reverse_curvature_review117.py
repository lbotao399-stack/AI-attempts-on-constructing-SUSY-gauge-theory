#!/usr/bin/env python3
"""Independent rational SU(2) and chronological noncommuting checks."""
from fractions import Fraction as F
from random import Random
from itertools import product
import sympy as S
rng=Random(117282)
I=(F(1),F(0),F(0),F(0)); zero=(F(0),)*4
def mul(u,v):
    w,x,y,z=u;a,b,c,d=v
    return (w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c+y*a+z*b-x*d,w*d+z*a+x*c-y*b)
def conj(u):return (u[0],-u[1],-u[2],-u[3])
def add(u,v):return tuple(a+b for a,b in zip(u,v))
def sc(u,s):return tuple(s*a for a in u)
def prod(*args):
    v=I
    for a in args:v=mul(v,a)
    return v
def unit():
    v=[rng.randrange(-3,4) for _ in range(3)]; n=1+sum(x*x for x in v)
    return (F(2-n,n),*(F(2*x,n) for x in v))
def T(a):return tuple(F(int(k==a+1),2) for k in range(4))
def jprod(*qs):
    v,d=I,zero
    for u,e in qs:v,d=mul(v,u),add(mul(d,u),mul(v,e))
    return v,d
def jinv(q):
    v,d=q
    return conj(v),conj(d)
def vdot(a,b):return sum(x*y for x,y in zip(a,b))
def vec(q):return tuple(a/2 for a in q[1:])  # one E14 clover face
def trvec(q,v):
    return prod(q,(F(0),*v),conj(q))[1:]

nface=nlink=nforce=0
for trial in range(24):
    N=4 if trial%2==0 else 6
    t0=0; x0=(0,0,0)
    # Underlying links temporal gauge, restored arbitrary frames lazily.
    spatial={}; frames={}
    def G(t,x):return frames.setdefault((t,x),unit()) if (t,x) not in frames else frames[(t,x)]
    def U(t,x,i):return spatial.setdefault((t,x,i),unit()) if (t,x,i) not in spatial else spatial[(t,x,i)]
    def move(x,i,sign):
        y=list(x);y[i]=(y[i]+sign)%N;return tuple(y)
    def real_sp(t,x,i):
        return prod(G(t,x),U(t,x,i),conj(G(t,move(x,i,1))))
    def real_tm(t,x):return mul(G(t,x),conj(G(t+1,x)))
    for s in range(3):
      x=x0;y=move(x,s,1);xm=move(x,s,-1)
      # The central original spatial derivative X_{e,a} at t=0.
      def edge(t,x,step,gen=None):
        i,sg=step
        if i==3:
            low=t if sg==1 else t-1
            q=(real_tm(low,x),zero)
            return (q if sg==1 else jinv(q)),(t+sg,x)
        base=x if sg==1 else move(x,i,-1)
        v=real_sp(t,base,i)
        d=zero
        if gen is not None and t==0 and base==x0 and i==s:
            d=prod(G(0,x0),T(gen),U(0,x0,s),conj(G(0,y)))
        q=(v,d); end=move(x,i,sg)
        return (q if sg==1 else jinv(q)),(t,end)
      def loop(t,x,steps,gen=None):
        t1,x1=t,x;fs=[]
        for st in steps:
            f,(t,x)=edge(t,x,st,gen);fs.append(f)
        assert (t,x)==(t1,x1)
        return jprod(*fs)
      def orientation(t,x,st,tt,gen=None):
        return loop(t,x,[st,tt,(st[0],-st[1]),(tt[0],-tt[1])],gen)
      def normq(t,x,q):return prod(conj(G(t,x)),q,G(t,x))
      def faces(x):
        a=(3,1);b=(s,1)
        paths=[(a,b),(b,(3,-1)),((3,-1),(s,-1)),((s,-1),a)]
        return [normq(0,x,orientation(0,x,*p)[0]) for p in paths]
      fx,fy=faces(x),faces(y)
      M=U(0,x,s)
      # The central outgoing x and incoming y faces cancel on each cut
      # under Ad M, independently of other links.
      assert fx[0]==prod(M,fy[3],conj(M))
      assert fx[1]==prod(M,fy[2],conj(M))
      nface+=2
      def latergrad(low,base,inc,a):
        g=U(low,base,s);h=U(low+1,base,s)
        return prod(h,T(a),conj(g))[0] if inc else prod(T(a),h,conj(g))[0]
      def earliergrad(low,base,inc,a):
        g=U(low,base,s);h=U(low+1,base,s)
        # vary actual earlier stored link, not by assuming sign.
        dg=mul(g,T(a)) if inc else mul(T(a),g)
        return prod(h,conj(dg))[0]
      for lo in (-1,0):
        for inc in (False,True):
          for a in range(3):
            assert latergrad(lo,x,inc,a)==-earliergrad(lo,x,inc,a)
            nlink+=1
      # Compare literal complete xi to outer stored link derivative ratios.
      vx=tuple(sum(vec(q)[a] for q in fx) for a in range(3))
      vy=tuple(sum(vec(q)[a] for q in fy) for a in range(3))
      xi=tuple(a-b for a,b in zip(vx,trvec(M,vy)))
      outer_minus=tuple(sum(latergrad(lo,xm,True,a) for lo in (-1,0)) for a in range(3))
      outer_plus=tuple(sum(latergrad(lo,y,False,a) for lo in (-1,0)) for a in range(3))
      expect=tuple(-a+b for a,b in zip(outer_minus,trvec(M,outer_plus)))
      assert xi==expect
      nface+=3
      # Evaluate actual six plaquette force contributions: temporal lower
      # and upper, two ± spatial faces in each perpendicular spatial axis.
      beta=F(rng.randrange(1,21),rng.randrange(1,8))
      force=[];siteforce=[]
      for a in range(3):
        # Actual variation on central stored link in original gauge frames.
        tmminus=orientation(-1,x,(3,1),(s,1),a)[1][0]
        tmplus=orientation(0,x,(3,1),(s,1),a)[1][0]
        # d_v from original compact spatial plaquettes incident to e.
        dv=F(0)
        for i in range(3):
          if i==s:continue
          dv+=orientation(0,x,(s,1),(i,1),a)[1][0]
          dv+=orientation(0,move(x,i,-1),(i,1),(s,1),a)[1][0]
        dminus=latergrad(-1,x,False,a);dplus=earliergrad(0,x,False,a)
        assert tmminus==dminus and tmplus==dplus
        force.append(-beta*(tmminus+tmplus+dv))
        siteforce.append(beta*(dminus+dplus+dv))
        nforce+=2
      # The actual contraction β XξE/4 equals the product of the
      # spatial and two-cut force ratios times the signed outer mark.
      expected_force=vdot(siteforce,tuple(a-b for a,b in zip(outer_minus,trvec(M,outer_plus))))/4
      assert vdot(force,xi)/4==expected_force
      nforce+=1
print(f"PASS {nface} reverse curvature central-face/outer ratio checks, {nlink} simultaneous-side derivative checks, {nforce} actual six-plaquette force and contraction checks")

# Exact noncommuting derivative and multiplier matrix fixture, with
# chronological order and link-local commuting raw derivatives.
kron=S.kronecker_product
I3=S.eye(3); D0=S.Matrix([[0,1,0],[-1,0,0],[0,0,0]])
P0=S.Matrix([[0,0,0],[0,0,2],[0,-2,0]])
D=kron(D0,I3); P=kron(I3,P0); I9=S.eye(9)
nalg=0
for t in range(12):
    M=kron(S.diag(2+t,-1,3),I3)
    f=S.diag(*[rng.randrange(-5,6) for _ in range(9)])
    J=S.diag(*[rng.randrange(1,9) for _ in range(9)]);C=J*J.T
    assert D*P==P*D and P*M==M*P and M*C==C*M and f*C==C*f
    assert D*M!=M*D and P*C!=C*P
    # Six chronological marked products with later derivatives -KD.
    actual=-P*f*C-f*C*P+D*P*M*C-M*C*D*P+D*M*C*P-P*M*C*D
    MP=(P*C-C*P)*C.inv()
    V=-P*f+D*P*M+D*M*(P-MP)
    assert actual==V*C-C*V.T and actual.T==-actual
    assert J.inv()*actual*J.inv().T==J.inv()*V*J-(J.inv()*V*J).T
    nalg+=3
print(f"PASS {nalg} exact noncommuting reverse-curvature source/relative adjoint placements")

# Two disjoint anchor product and raw chronological clock placement.
# Use sparse matrices for two 9-dimensional independent link pairs, C at
# common site genuinely nonfactorized. This finite model is algebraic
# only, not a literal full gauge/Fock regulator or continuum hard proof.
Sp=S.SparseMatrix
k=lambda a,b:Sp(kron(a,b))
I81=Sp(S.eye(81));I9=Sp(I9);D=Sp(D);P=Sp(P)
M=Sp(M);f=Sp(f)
Dx,Px,Mx,fx=(k(z,I9) for z in (D,P,M,f))
Dy,Py,My,fy=(k(I9,z) for z in (D,P,M,f))
J=Sp(S.diag(*[rng.randrange(1,6) for _ in range(81)]));C=J*J.T;Ji=J.inv()
def branches(D,P,M,f):
    # L C R with original pointwise branch products, signs included.
    return [(-P*f,I81),( -f,P),(D*P*M,I81),(-M,D*P),(D*M,P),(-P*M,D)]
# For each pair of literal same-center disjoint branches independently
# verify the relative commutator contact formula, including its sign.
nx=0
for Lx,Rx in branches(Dx,Px,Mx,fx):
  for Ly,Ry in branches(Dy,Py,My,fy):
    assert Lx*Ly==Ly*Lx and Rx*Ry==Ry*Rx
    literal=Ji*Lx*Ly*C*Ry*Rx*Ji.T
    ax=Ji*Lx*J; ay=Ji*Ly*J; bx=J.T*Rx*Ji.T; by=J.T*Ry*Ji.T
    ordinary=ax*bx*ay*by
    assert literal-ordinary==ax*(ay*bx-bx*ay)*by
    nx+=1
print(f"PASS {nx} disjoint nonfactorized literal same-center branch relative contact identities")

# Chronological shifted marks at neighboring slices, raw marked cut
# expressions calculated first, independently of one-site placements.
# K is chosen commuting raw D,P, but generally does not commute C,M,f.
# K on each 3-d factor constant on its active rotation block.
Kb=k(S.diag(2,2,3),S.diag(5,7,7))
K=k(Kb,Kb)
assert all(K*z==z*K for z in (Dx,Px,Dy,Py))
Cs=[]
for i in range(5):
    diag=[rng.randrange(1,13) for _ in range(81)]
    Cs.append(Sp(S.diag(*diag)))
# Branch spec raw lower and upper cut factors, central multiplier.
def raw(D,P,M,f):
    return [(-P,I81,f),(I81,-P,f),(D*P,I81,M),(I81,-D*P,M),( -D,-P,M),(-P,D,M)]
# Three arbitrary later endpoint vectors; actual chain and reduced
# chain act right-to-left in increasing-time matrix product.
Phi=Sp(81,3,{(i,j):rng.randrange(-2,3) for i in range(81) for j in range(3)})
nclock=0
for off in (-1,0,1):
  tx=2;ty=tx+off
  for bx in range(6):
    for by in range(6):
      cut=[I81 for _ in range(6)];mid=[I81 for _ in range(5)]
      left=[I81 for _ in range(5)];right=[I81 for _ in range(5)]
      for t,b,D,P,M,f in ((tx,bx,Dx,Px,Mx,fx),(ty,by,Dy,Py,My,fy)):
        dl,du,m=raw(D,P,M,f)[b]
        cut[t]=cut[t]*dl
        cut[t+1]=cut[t+1]*du
        mid[t]=mid[t]*m
        l,r=branches(D,P,M,f)[b]
        left[t]=left[t]*l;right[t]=right[t]*r
      v=Phi;w=Phi
      for i in reversed(range(6)):
        v=K*cut[i]*v;w=K*w
        if i:
            v=mid[i-1]*Cs[i-1]*v
            w=left[i-1]*Cs[i-1]*right[i-1]*w
      assert v==w
      nclock+=1
print(f"PASS {nclock} raw signed earlier-left chronological products at shifts −1,0,+1 and six branch choices each")
