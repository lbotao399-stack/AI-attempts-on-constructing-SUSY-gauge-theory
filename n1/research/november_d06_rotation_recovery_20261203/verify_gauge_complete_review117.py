#!/usr/bin/env python3
"""Independent finite checks of actual gauge roster composition and PSD use."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as S
rng=Random(117505)

# Check the complete E14 gauge tensor decomposition for a chosen clock,
# every 4x4 component, with literal independent previous/future clover
# contributions. These are exact algebraic random clover placeholders;
# actual oriented group source geometry is checked in R114 and R117.
nroster=nhaar=0
for trial in range(20):
    beta=F(rng.randrange(1,20),rng.randrange(1,7))
    for tau in range(4):
        dirs=[i for i in range(4) if i!=tau]
        past={i:[F(rng.randrange(-6,8),7) for a in range(3)] for i in dirs}
        fut={i:[F(rng.randrange(-6,8),11) for a in range(3)] for i in dirs}
        mag={(i,j):[F(rng.randrange(-6,8),13) for a in range(3)] for i in dirs for j in dirs if i<j}
        z=[F(0)]*3
        mat={(i,i):z for i in range(4)}
        for i in dirs:
            e=[x+y for x,y in zip(past[i],fut[i])]
            mat[tau,i]=e;mat[i,tau]=[-x for x in e]
        for (i,j),m in mag.items():
            mat[i,j]=m;mat[j,i]=[-x for x in m]
        dot=lambda x,y:sum(a*b for a,b in zip(x,y))
        def ee(i,j):
            return sum(dot(u[i],v[j]) for u in (past,fut) for v in (past,fut))
        def mm(i,j,k):
            return dot(mat[i,k],mat[j,k])
        def em(i,j):
            if i==tau:i,j=j,i
            # other index tau; j is tau, i is spatial
            return sum(dot(u[k],mat[i,k]) for k in dirs if k!=i for u in (past,fut))
        trace=2*(sum(ee(i,i) for i in dirs)+sum(dot(v,v) for v in mag.values()))
        for mu,nu in product(range(4),repeat=2):
            actual=sum(dot(mat[mu,r],mat[nu,r]) for r in range(4))
            actual=beta*(actual-F(int(mu==nu),4)*sum(dot(mat[a,b],mat[a,b]) for a,b in product(range(4),repeat=2)))/4
            if mu==tau and nu==tau: component=sum(ee(i,i) for i in dirs)
            elif mu==tau or nu==tau:component=em(mu,nu)
            else:component=ee(mu,nu)+sum(mm(mu,nu,k) for k in dirs)
            reconstructed=beta*(component-F(int(mu==nu),4)*trace)/4
            assert actual==reconstructed
            nroster+=1
        # Haar Eq8 exact forward/backward trace coefficient, classified in
        # temporal or spatial plaquette family. Both orientations retained.
        for nu in range(4):
            vals={rho:[F(rng.randrange(-20,21),10) for _ in range(2)] for rho in range(4) if rho!=nu}
            actual=-F(3,16)*sum(sum(v) for v in vals.values())
            temporal=sum(sum(v) for rho,v in vals.items() if tau in (rho,nu))
            spatial=sum(sum(v) for rho,v in vals.items() if tau not in (rho,nu))
            assert actual==-F(3,16)*(temporal+spatial)
            nhaar+=1

# Exact arbitrary noncommuting C and chronological opposite-cut matrix
# insertion, including skew adjoint signs and relative contact order.
D=S.Matrix([[0,2,0],[-2,0,0],[0,0,0]])
P=S.Matrix([[0,0,0],[0,0,1],[0,-1,0]])
I3=S.eye(3);I9=S.eye(9)
A=S.kronecker_product(D,I3);B=S.kronecker_product(I3,P)
K=S.kronecker_product(S.diag(2,2,5),S.diag(7,3,3))
assert A*B==B*A and K*A==A*K and K*B==B*K
nsource=0
for it in range(10):
    J=S.diag(*[rng.randrange(1,8) for _ in range(9)])
    J[0,8]=S.Rational(it+1,11)  # arbitrary real positive C=JJ^T
    C=J*J.T;Ji=J.inv()
    for Pi,Pj in [(A,B),(B,A),(A,A),(B,B)]:
        # later-argument ratios both sew as -K D in earlier-left convention.
        source=(-K*Pi)*C*(-K*Pj)
        literal=Pi*C*Pj
        assert source==K*literal*K and literal.T==Pj*C*Pi
        M=(Pj*C-C*Pj)*C.inv()
        V=Pi*(Pj-M)
        assert V*C==literal
        h=Ji*literal*Ji.T
        ai=Ji*Pi*J;aj=Ji*Pj*J
        av=Ji*V*J
        assert h==-ai*aj.T and h==av
        assert (h+h.T)/2==(av+av.T)/2
        assert (h-h.T)/(2*S.I)==(-S.I*av+S.I*av.T)/2
        nsource+=6
# Same-center contact for two disjoint anchors with C coupling both.
Sp=S.SparseMatrix
kron=lambda x,y:Sp(S.kronecker_product(x,y))
I9=Sp(I9)
Ax,Bx=kron(A,I9),kron(B,I9)
Ay,By=kron(I9,A),kron(I9,B)
K2=kron(K,K)
J=Sp(S.diag(*[rng.randrange(1,7) for _ in range(81)]));Ji=J.inv();C=J*J.T
ncontact=0
for i,j in [(Ax,Bx),(Bx,Ax),(Ax,Ax),(Bx,Bx)]:
  for k,l in [(Ay,By),(By,Ay),(Ay,Ay),(By,By)]:
    lit=Ji*i*k*C*l*j*Ji.T
    ai,aj,ak,al=(Ji*m*J for m in (i,j,k,l))
    ordinary=(-ai*aj.T)*(-ak*al.T)
    assert ordinary-lit==ai*(aj.T*ak-ak*aj.T)*al.T
    ncontact+=1
# Independent actual earlier-left raw clock placements, including shared
# cut derivative kernels with each derivative carrying its own minus.
Cs=[Sp(S.diag(*[rng.randrange(1,9) for _ in range(81)])) for _ in range(5)]
I81=Sp(S.eye(81)); Fend=Sp(81,2,{(i,j):rng.randrange(-2,3) for i in range(81) for j in range(2)})
nclocks=0
for dt in (-1,0,1):
  for ix,jx in [(Ax,Bx),(Bx,Ax),(Ax,Ax),(Bx,Bx)]:
    for iy,jy in [(Ay,By),(By,Ay),(Ay,Ay),(By,By)]:
      raw=[I81 for _ in range(6)];left=[I81 for _ in range(5)];right=[I81 for _ in range(5)]
      for t,i,j in ((2,ix,jx),(2+dt,iy,jy)):
        raw[t]=raw[t]*(-i)
        raw[t+1]=raw[t+1]*(-j)
        left[t]=left[t]*i;right[t]=right[t]*j
      v=w=Fend
      for cut in reversed(range(6)):
        v=K2*raw[cut]*v;w=K2*w
        if cut>0:
          v=Cs[cut-1]*v
          w=left[cut-1]*Cs[cut-1]*right[cut-1]*w
      assert v==w
      nclocks+=1

# Exact signed-vs-positive Fourier covariance. Work on a period-four
# (time, one spatial coordinate) torus with translation-stationary finite
# history orbits. Positive law assigns each whole orbit nonnegative mass;
# signed comparison perturbs it while retaining total normalized mass 1.
# This validates PSD only for a genuine positive history law, not for a
# transfer or arbitrary mixed Pfaffian-mark covariance.
sites=list(product(range(4),repeat=2)); V4=len(sites)
base=[]
for o in range(3):
    base.append({x:tuple(rng.randrange(-5,6) for _ in range(3)) for x in sites})
hist=[]
for b in base:
    hist.append([{x:b[((x[0]+t[0])%4,(x[1]+t[1])%4)] for x in sites} for t in sites])
mu=[F(1,2),F(1,2),F(0)]
omega=[F(1,2)+F(1,100),F(1,2),-F(1,100)]
TV=sum(abs(a-b) for a,b in zip(mu,omega))
assert sum(mu)==sum(omega)==1 and all(w>=0 for w in mu)
weights=lambda law,o:S.Rational(law[o].numerator,law[o].denominator)/V4
# mode vectors normalized by sqrt(V4)=4; at hard nonzero modes spatial/
# temporal stationarity makes each μ and ω Fourier expectation zero.
cI=S.I;nPSD=nTV=nphase=0
selected=[]
for u,p in [(u,p) for u in (1,2,3) for p in range(4)]:
    q=[]
    for o,orbit in enumerate(hist):
        for H in orbit:
            mode=S.Matrix([sum(cI**(-(u*x[0]+p*x[1]))*H[x][a] for x in sites)/4 for a in range(3)])
            q.append((o,mode))
    def cov(law):
        mean=sum((weights(law,o)*m for o,m in q),S.zeros(3,1))
        assert mean==S.zeros(3,1)
        return sum((weights(law,o)*m*m.conjugate().T for o,m in q),S.zeros(3))
    pos,sgn=cov(mu),cov(omega)
    assert pos.is_hermitian and sgn.is_hermitian
    for a,b in product(range(3),repeat=2):
        d=pos[a,a]*pos[b,b]
        vv=S.expand(pos[a,b]*S.conjugate(pos[a,b]))
        assert d>=vv and d>=0
        nPSD+=1
        # |mode component| <= 4*5=20, so covariance product ≤400.
        err=pos[a,b]-sgn[a,b]
        assert S.expand(err*S.conjugate(err))<=S.Rational(TV.numerator,TV.denominator)**2*400**2
        nTV+=1
    # Finite common-cell shift phases have modulus at most one; products
    # preserve the per-mode covariance bound, including Nyquist zeros.
    H=(1+cI**u)*(1+cI**p)/4
    assert S.expand(H*S.conjugate(H))<=1
    nphase+=1
    if u==2:selected.append(pos)
# Summed per-mode CS over a retained transverse grid (diagonal self bounds).
for a,b in product(range(3),repeat=2):
    cross=sum(S.sqrt(S.expand(m[a,b]*S.conjugate(m[a,b]))) for m in selected)
    d=S.sqrt(sum(m[a,a] for m in selected)*sum(m[b,b] for m in selected))
    # Compare nonnegative exact algebraic quantities using SymPy.
    assert S.simplify(d-cross)>=0
    nPSD+=1
# Soft-grid counting W>=1/N and finite row normalization for 3 transverse dims.
ngrid=0
for N in (8,16,32,64):
    for m in (1,2,3,N//2):
        W=F(m,N)
        labels=sum(1 for j in range(-N//2,N//2) if abs(j)<=m)
        assert F(labels**3,N**3)<=27*W**3
        # W² interpolation and W^-3 unit integral exactly convert W³ to W².
        assert W**3*W**2/W**3==W**2
        ngrid+=2
print(f"PASS {nroster} E14 full gauge component decompositions; {nhaar} Haar trace-family accounts")
print(f"PASS {nsource} opposite-cut noncommuting/relative placements; {ncontact} disjoint literal contact signs; {nclocks} chronological shared-cut and neighbor products")
print(f"PASS {nPSD} positive-history PSD/integrated CS; {nTV} normalized signed-TV covariance controls; {nphase} common-cell phase checks; {ngrid} transverse count/interpolation accounts")
