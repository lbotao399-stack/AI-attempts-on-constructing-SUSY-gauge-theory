"""Independent exact Hessian review: genuine all-AP toron, physical-pole signs,
and rectangular weighted norm comparison. Finite checks, not hard bounds."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sympy as s
from sympy.polys.matrices import DomainMatrix

# Integer Laurent exponents of fundamental toron and two marked links.
# (seam exponent of i, outgoing e angle-half variable, incoming f variable).
def shift(v,d,N):
    w=list(v);w[d]=(w[d]+1)%N
    return tuple(w)
def loop_counts(N,d):
    sites=list(product(range(N),repeat=3)); x=(0,0,0); y=shift(x,d,N)
    z=list(x); z[d]=N-1; z=tuple(z)
    e=(x,d); f=(z,d)
    plus=minus=0
    for a in sites:
        for i,j in ((0,1),(0,2),(1,2)):
            edges=[((a,i),1),((shift(a,i,N),j),1),((shift(a,j,N),i),-1),((a,j),-1)]
            ex=[sum(sign*((v[mu]==N-1) if k==0 else ((v,mu)==(e if k==1 else f))) for (v,mu),sign in edges) for k in range(3)]
            # The flat seam toron cancels on every plaquette; marked edges
            # have their own four Wilson faces and no joint face.
            assert ex[0]==0 and abs(ex[1])+abs(ex[2])<=1
            plus+=abs(ex[1]);minus+=abs(ex[2])
    assert (plus,minus)==(4,4)
    # Connected nonseam tree exists after removing e/f.
    seen={x}
    while True:
        new=seen|{shift(a,mu,N) for a in seen for mu in range(3) if a[mu]<N-1 and (a,mu)!=e}
        new|={a for a in sites for mu in range(3) if a[mu]<N-1 and (a,mu)!=e and shift(a,mu,N) in seen}
        if new==seen:break
        seen=new
    assert len(seen)==len(sites)
    return sites,e,f,y,z

def mat(N,k,e,f,a,b,charge=1,drop_e=False,drop_f=False):
    """Actual AP sign * charged adjoint phase, on the seam toron.
    a,b = exp(i theta),exp(i phi) as formal rationals; a=b=1 on flat toron.
    """
    sites=list(product(range(N),repeat=3)); idx={v:i for i,v in enumerate(sites)}
    a,b=s.sympify(a),s.sympify(b)
    M=s.eye(len(sites))
    for v in sites:
        for d in range(3):
            if (drop_e and (v,d)==e) or (drop_f and (v,d)==f):continue
            w=shift(v,d,N);i=idx[v];j=idx[w]
            ap=-1 if v[d]==N-1 else 1
            toron=(-1 if charge else 1) if ap==-1 else 1
            R=(a if (v,d)==e else (b if (v,d)==f else s.Integer(1)))**charge
            M[i,j]-=k*ap*toron*R
            M[j,i]-=k*ap*toron/R
    return M,idx

def fast_inv(M):
    return DomainMatrix.from_Matrix(M).to_field().inv().to_Matrix()
def fast_det(M):
    return DomainMatrix.from_Matrix(M).to_field().det().element if False else M.det(method='domain-ge')

records=0; derivatives=0; geometry=0
for period in (2,4):
  for d in range(3) if period==2 else (0,):
    sites,e,f,y,z=loop_counts(period,d);geometry+=1
    for k in (s.Rational(1,8),s.Rational(7,48)) if period==2 else (s.Rational(1,8),):
        G,idx=mat(period,k,e,f,1,1,drop_e=True)
        H=fast_inv(G)
        x=e[0];ix,iy,iz=idx[x],idx[y],idx[z]
        aa,bb,cc=H[ix,ix],H[iy,iy],H[ix,iy]
        C=aa*H[iz,iy]-H[ix,iz]*H[ix,iy]
        rest=[i for i in range(len(sites)) if i!=ix]
        # Schur complement sign argument checked directly.
        R=fast_inv(G.extract(rest,rest))
        assert C==aa*R[rest.index(iz),rest.index(iy)]>=0 and cc>0
        A=1-k*k*(aa*bb-cc*cc);B=2*k*cc
        assert A>B>0 and A/B>1
        neutral,_=mat(period,k,e,f,1,1,charge=0)
        # Neutral AP seam is genuinely different from charged sector at toron.
        full0,_=mat(period,k,e,f,1,1)
        assert neutral!=full0
        det0=fast_det(G)
        for u in (s.Rational(1,3),s.Rational(1),s.Rational(2),s.Rational(-3,2)):
            actual,_=mat(period,k,e,f,u,1)
            minus,_=mat(period,k,e,f,u,1,charge=-1)
            neutral2,_=mat(period,k,e,f,u,2,charge=0)
            assert minus==actual.T and neutral2==neutral
            L=A-k*cc*(u+1/u)
            assert fast_det(actual)==det0*L
            records+=1
            # Derivative wrt angles divided by i, direct matrix log-determinant
            # derivative evaluated at a real Laurent fixture (not a sampled pole).
            dot=s.zeros(len(sites))
            dot[ix,iy]-=k*u; dot[iy,ix]+=k/u
            dot[iz,ix]-=k; dot[ix,iz]+=k
            if L!=0:
                got=L*s.trace(fast_inv(actual)*dot)
                expected=-(k*cc+k*k*C)*(u-1/u)
                assert got==expected,(period,k,u,got,expected)
                derivatives+=1

# Exact complementary occupations, including integer-spin zero charge modes.
neutral_counts=0
for m,nz in ((1,1),(2,0),(2,3),(3,2),(4,2),(5,3)):
    charges=[1]*m+[-1]*m+[0]*nz
    masks=[q for q in product((0,1),repeat=len(charges)) if sum(a*b for a,b in zip(q,charges))==0]
    d=len(masks)
    assert d==2**nz*comb(2*m,m)
    assert all(sum(q[i] for q in masks)*2==d for i in range(len(charges)))
    neutral_counts+=len(masks)

# A truly joint contraction not necessarily a tensor product. Each summand
# is a signed permutation, so their convex combination has operator norm <=1.
# Rectangular input bandwidth is determined from its actual nonzero entries.
weights=0; strict=0
for shape in ((3,3),(2,3,4),(3,4,2)):
    labs=list(product(*(range(n) for n in shape)));n=len(labs)
    for shiftval in (1,2,3,5):
      perms=[list(range(n)),[(i+shiftval)%n for i in range(n)],[(n-1-i) for i in range(n)]]
      M=[[Q(0) for _ in labs] for _ in labs]
      for a,p in zip((Q(1,5),Q(2,5),Q(2,5)),perms):
        for j,i in enumerate(p):
          M[i][j]+=a*((-1)**(i+j+shiftval))
      ds=[max(abs(labs[i][m]-labs[j][m]) for i,j in product(range(n),repeat=2) if M[i][j]) for m in range(len(shape))]
      W=lambda jj: __import__('functools').reduce(lambda a,b:a*b,(Q(1,(x+1)**(m+1)) for m,x in enumerate(jj)),Q(1))
      roots=[W(j) for j in labs]; high=[W(tuple(x+d for x,d in zip(j,ds))) for j in labs]; low=[W(tuple(max(x-d,0) for x,d in zip(j,ds))) for j in labs]
      for seed in range(9):
        p=[Q(((j+1)*(seed+3))%17-8,1+seed%3) for j in range(n)]
        for sign in (-1,1):
          v=[a*(w if sign==1 else 1/w) for a,w in zip(p,roots)]
          u=[sum(a*b for a,b in zip(row,v)) for row in M]
          lhs=sum((a/w if sign==1 else a*w)**2 for a,w in zip(u,roots))
          rhs=sum((a*w/h if sign==1 else a*l/w)**2 for a,w,h,l in zip(p,roots,high,low))
          assert lhs<=rhs
          weights+=1;strict+=lhs<rhs
print(f"PASS {geometry} AP toron face/tree checks, {records} exact charged determinant/AP neutral checks, {derivatives} direct general-volume Cartan slopes, {neutral_counts} neutral occupations, {weights} joint bandwidth comparisons ({strict} strict)")

# Genuine Cholesky-site/midpoint pair commutator difference. Nontrivial K,
# invertible J, T and X distinct, Hermitian adjoint including complex entries.
bridges=0; arcs=0; strict_bridge=0
U=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],[s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
Khalf=s.diag(s.Rational(1,3),s.Rational(2,5),s.Rational(3,7))
for roots in ((3,2,1),(2,2,1),(1,1,1)):
    R=s.diag(*[s.Integer(x) for x in roots]);Y=U*R
    J=Khalf.inv()*Y.H
    assert J.H*Khalf==Y
    X=Y.H*Y;T=Y*Y.H; C=J*J.H
    for v01,v02,v12 in product((0,1,s.I,-1+s.I),repeat=3):
        V=s.Matrix([[s.I,v01,v02],[-s.conjugate(v01),0,v12],[-s.conjugate(v02),-s.conjugate(v12),-s.I]])
        assert V.H==-V
        a=J.inv()*V*J;b=Khalf*V*Khalf.inv();h=a+a.H
        assert (Y.H*a-b*Y.H).applyfunc(s.simplify)==s.zeros(3)
        # h is the exact relative derivative [V,C], including noncommutation.
        assert (J.inv()*(V*C-C*V)*J.H.inv()-h).applyfunc(s.simplify)==s.zeros(3)
        ae=(U.H*a*U).applyfunc(s.simplify)
        he=(U.H*h*U).applyfunc(s.simplify)
        for N in (2,4,8):
            direct=s.simplify(s.trace(X**N*(b*b.H-b.H*b))-s.trace(T**N*(a*a.H-a.H*a)))
            paired=s.Integer(0); Fhard=s.Integer(0)
            for i,j in ((0,1),(0,2),(1,2)):
                q=s.Rational(roots[j]**2,roots[i]**2);p=s.Integer(roots[i])**(2*N)
                assert s.simplify(ae[i,j]-s.Rational(roots[j],roots[i])*b[i,j])==0
                w=s.simplify(p*(1-q**N)*(1-q)*(s.Abs(b[i,j])**2+s.Abs(b[j,i])**2/q))
                assert w>=0
                paired+=w
                den=1+q*q # hard u=pi/2
                if N%4==0:
                    # Exact separated Hermitian arc weight; at ties zero.
                    Fhard+=s.simplify(p*(1-q**N)*(1-q*q)/den*s.Abs(he[i,j])**2)
                    arcs+=1
            assert s.simplify(direct-paired)==0
            if N%4==0:
                assert Fhard<=4*paired
            strict_bridge+=int(bool(direct>0));bridges+=1
print(f"PASS {bridges} noncommuting physical relative commutator differences ({strict_bridge} positive), {arcs} positive hard spectral arc checks")

# Non-skew one-side extension and exact disjoint-anchor joint jet defect.
non_skew=0; joint_contact=0
Khalf=s.diag(1,s.Rational(2,3),s.Rational(3,5))
Y=U*s.diag(3,2,1); J=Khalf.inv()*Y.H; T=Y*Y.H; X=Y.H*Y
for u,v in product((0,1,s.I,-1+s.I),repeat=2):
    V=s.Matrix([[1,u,0],[0,2,v],[u,v,-s.I]])
    a=J.inv()*V*J;b=Khalf*V*Khalf.inv();h=a+a.H
    C=J*J.H
    assert (Khalf*(V*C+C*V.H)*Khalf-Y.H*h*Y).applyfunc(s.simplify)==s.zeros(3)
    for N in (2,4):
        direct=s.trace(X**N*(b*b.H-b.H*b))-s.trace(T**N*(a*a.H-a.H*a))
        expect=0
        for i,j in ((0,1),(0,2),(1,2)):
            q=X[j,j]/X[i,i]
            expect+=X[i,i]**N*(1-q**N)*(1-q)*(s.Abs(b[i,j])**2+s.Abs(b[j,i])**2/q)
        assert s.simplify(direct-expect)==0
        non_skew+=1
    # disjoint raw even local operators modeled by distinct tensor factors,
    # with a nonfactorizing Cholesky site J.
    vx=s.kronecker_product(s.Matrix([[1,u],[0,s.I]]),s.eye(2))
    vy=s.kronecker_product(s.eye(2),s.Matrix([[0,v],[1,2]]))
    assert vx*vy==vy*vx
    J4=s.Matrix([[2,1,s.I,1],[0,1,2,0],[0,0,3,-1],[0,0,0,1]])
    C4=J4*J4.H; j4=J4.inv(); a1=j4*vx*J4; a2=j4*vy*J4
    exact=j4*(vx*vy*C4+vx*C4*vy.H+vy*C4*vx.H+C4*vy.H*vx.H)*j4.H
    defect=(a1+a1.H)*(a2+a2.H)+a2*a1.H-a1.H*a2
    assert (exact-defect).applyfunc(s.simplify)==s.zeros(4)
    joint_contact+=1
print(f"PASS {non_skew} general non-skew one-side commutator difference checks, {joint_contact} exact disjoint-anchor joint jet corrections")
