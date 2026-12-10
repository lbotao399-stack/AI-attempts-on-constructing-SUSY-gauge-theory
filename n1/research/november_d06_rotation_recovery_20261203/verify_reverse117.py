#!/usr/bin/env python3
"""R117 exact finite reverse source and local coherent contact checks; no uniform physical simulation."""
import random
import itertools as it
import sympy as s
R=s.Rational; I=s.I
rng=random.Random(11817)

def eq(a,b): return all(s.expand(v)==0 for v in s.SparseMatrix(a-b).todok().values())
def kron(a,b): return s.kronecker_product(s.SparseMatrix(a),s.SparseMatrix(b))
def adj(q):
    t,x,y,z=q
    return s.Matrix([[t*t+x*x-y*y-z*z,2*(x*y-t*z),2*(x*z+t*y)],
                     [2*(x*y+t*z),t*t-x*x+y*y-z*z,2*(y*z-t*x)],
                     [2*(x*z-t*y),2*(y*z+t*x),t*t-x*x-y*y+z*z]])
units=[(1,0,0,0),(R(1,2),)*4]
for k in range(1,4):
    for sign in (-1,1): units.append(tuple(R(3,5) if i==0 else R(4*sign,5) if i==k else 0 for i in range(4)))
for u in units:
    U=adj(u); assert eq(U.T*U,s.eye(3)) and U.det()==1

eps=s.Matrix([[0,1],[-1,0]])
paulis=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
z2=s.zeros(2); gi=[s.diag(1,1,-1,-1)]+[s.BlockMatrix([[z2,I*p],[-I*p,z2]]).as_explicit() for p in paulis]
g5=gi[0]*gi[1]*gi[2]*gi[3]; C4=s.BlockMatrix([[z2,eps],[eps,z2]]).as_explicit()
nt,ns=4,4; sites=list(it.product(range(nt),range(ns))); index={p:i for i,p in enumerate(sites)}
dim=3*len(sites); ID=s.eye(4*dim)
C=kron(C4,s.eye(dim)); G0=kron(gi[0],s.eye(dim)); G5=kron(g5,s.eye(dim));
qp=lambda X:-C*X.T*C

def shift(axis,temporal_gauge):
    d={}; period=(nt,ns)[axis]
    for p in sites:
        q=list(p); se=-1 if p[axis]==period-1 else 1
        q[axis]=(q[axis]+1)%period; q=tuple(q)
        U=s.eye(3) if axis==0 and temporal_gauge and se==1 else adj(rng.choice(units)); U=se*U
        for i,j in it.product(range(3),repeat=2):
            if U[i,j]:d[3*index[p]+i,3*index[q]+j]=U[i,j]
    return s.SparseMatrix(dim,dim,d)
def slice_indices(t,spin=4): return [a*dim+3*index[(t,x)]+k for a in range(spin) for x in range(ns) for k in range(3)]

nc=0; nb=0; ncoh=0; nproj=0
for geom in (0,1):
    t0=shift(0,geom==0); ts=shift(1,False)
    T0=kron(s.eye(4),t0); Ts=kron(s.eye(4),ts)
    Pm=(ID-G0)/2; Pp=(ID+G0)/2
    H=Pm*T0+Pp*T0.T; Hs=H.H; nabla=(T0-T0.T)/2
    assert eq(H*Hs,ID) and eq(Hs*H,ID) and eq(qp(H),H) and eq(qp(Hs),Hs); nc+=4
    assert eq(nabla,-G0*(H-Hs)/2); nc+=1
    for si,pauli in enumerate(paulis,1):
        Gs=kron(gi[si],s.eye(dim)); sm=(ID-Gs)/2; sp=(ID+Gs)/2
        Ds=(4-R(1,37))*ID-sm*Ts-sp*Ts.T; D=Ds-H
        assert eq(qp(Ds),Ds) and eq(qp(D),D); nc+=2
        for t in (1,2):
            weights={p:(rng.randrange(-3,4) if p[0]==t else 0) for p in sites}
            f0=s.diag(*[weights[p] for p in sites for k in range(3)]); f=kron(s.eye(4),f0)
            V0=(ts.T*f0-f0*ts)/2; W0=(f0*ts+ts.T*f0)/2
            B=-sm*f*Ts+sp*Ts.T*f
            assert eq(B,kron(s.eye(4),V0)+Gs*kron(s.eye(4),W0)); nb+=1
            assert eq(V0.T,-V0) and eq(W0.T,W0); nb+=2
            assert eq(qp(B),-B) and eq(C*B,(C*B).T) and eq(B.H,-G5*B*G5); nb+=3
            K=(B*nabla+nabla*B)/2; Kin=-(B*G0*H+G0*H*B)/4; Kout=(B*G0*Hs+G0*Hs*B)/4
            assert eq(K,Kin+Kout) and eq(qp(K),K) and eq(qp(Kin),Kin) and eq(qp(Kout),Kout); nb+=4
            A0=G0*B; A0q=qp(A0); L=-(A0q*Ds+Ds*A0)/4
            assert eq(A0q,B*G0) and s.trace(A0)==0; nb+=2
            assert eq(Kin,L+(A0q*D+D*A0)/4); nb+=1
            assert eq(qp(L),L) and eq(L.H,G5*L*G5); nb+=2
            pin=G5*G0
            assert eq(pin*L*pin.inv(),-L); nb+=1
            # Purely temporal-gauge local pair, noncommuting spatial transport and f.
            if geom==0:
                d=3*ns; It=s.eye(2*d); Z=s.zeros(2*d)
                E=kron(eps,s.eye(d)); P=kron(pauli,s.eye(d)); S=s.BlockMatrix([[Z,E],[It,Z]]).as_explicit()
                Cslice=kron(C4,s.eye(d)); Bt=B.extract(slice_indices(t),slice_indices(t))
                vt=V0.extract(slice_indices(t,1),slice_indices(t,1)); wt=W0.extract(slice_indices(t,1),slice_indices(t,1))
                V=kron(s.eye(2),vt); W=kron(s.eye(2),wt)
                coeff=s.BlockMatrix([[I*E*P*W,-V],[V,-I*P*W*E]]).as_explicit()
                assert eq(S.T*Cslice*Bt*S,coeff); ncoh+=1
                Pminus=s.diag(*([0]*(2*d)+[1]*(2*d))); Pplus=s.eye(4*d)-Pminus
                # Q=λ^T CKλ/2; off-diagonal chronological coefficient is CK forward, since CK skew.
                for early,late,upper in ((t,t+1,True),(t-1,t,False)):
                    raw=(C*K).extract(slice_indices(early),slice_indices(late))
                    rawi=(C*Kin).extract(slice_indices(early),slice_indices(late))
                    rawo=(C*Kout).extract(slice_indices(early),slice_indices(late))
                    assert eq(raw,Cslice*Bt/4); ncoh+=1
                    expected_i=Cslice*(Bt*Pminus if upper else Pminus*Bt)/4
                    expected_o=Cslice*(Bt*Pplus if upper else Pplus*Bt)/4
                    assert eq(rawi,expected_i) and eq(rawo,expected_o); nproj+=2
                    in_coh=S.T*rawi*S; out_coh=S.T*rawo*S
                    # Earlier/later fields ordered [psi,bar]; upper inner has only later psi,
                    # lower inner only earlier bar. The complementary pair exactly survives.
                    if upper:
                        assert eq(in_coh[:,2*d:],s.zeros(4*d,2*d)) and eq(out_coh[:,:2*d],s.zeros(4*d,2*d)); nproj+=2
                    else:
                        assert eq(in_coh[:2*d,:],s.zeros(2*d,4*d)) and eq(out_coh[2*d:,:],s.zeros(2*d,4*d)); nproj+=2
                    assert eq(in_coh+out_coh,coeff/4); nproj+=1

# Exact local CAR contact reordering with full relative linear operators.
def fock(n):
    d=1<<n; c=[]
    for i in range(n): c.append(s.SparseMatrix(d,d,{(m^(1<<i),m):(-1)**((m&((1<<i)-1)).bit_count()) for m in range(d) if m>>i&1}))
    return c,[x.H for x in c],s.eye(d),s.zeros(d)
def prod(xs,Id):
    q=Id
    for x in xs:q=q*x
    return q
n=4;c,cd,Id,Z=fock(n)
# Exact positive Gaussian Cholesky J with mixed linear CAR across distinct modes.
Q=s.diag(R(2,3),R(3,4),R(4,5),R(5,6))
for i in range(n-1): Q[i,i+1]=Q[i+1,i]=R(i+1,29)
Dg=s.zeros(1<<n)
for a,b in it.product(range(1<<n),repeat=2):
    aa=[i for i in range(n) if a>>i&1]; bb=[i for i in range(n) if b>>i&1]
    if len(aa)==len(bb): Dg[a,b]=Q.extract(aa,bb).det() if aa else 1
P0=R(1,5)*c[0]*c[1]+R(1,7)*c[1]*c[2]+R(1,9)*c[2]*c[3]
J=(Id+P0+P0*P0/2)*Dg; Ji=J.inv(); Cden=J*J.H
U=[Ji*x*J for x in c]; Ut=[x.H for x in U]
# Normal-order a tagged relative word recursively. Creator: 'b', annihilator: 'p'.
def normal(w):
    for k in range(len(w)-1):
        if w[k][0]=='b' and w[k+1][0]=='p':
            u,v=w[k],w[k+1]; g=Ut[u[1]]*U[v[1]]+U[v[1]]*Ut[u[1]]
            assert eq(g,g[0,0]*Id)
            a=normal(w[:k]+(v,u)+w[k+2:]); b=normal(w[:k]+w[k+2:])
            return -a+g[0,0]*b
    return prod([U[i] if t=='p' else Ut[i] for t,i in w],Id)
marks0=[(('p',0),('p',1)),(('b',0),('b',1)),(('p',0),('b',1)),(('p',0),('p',1),('b',0),('b',1))]
marks1=[(('p',2),('p',3)),(('b',2),('b',3)),(('p',2),('b',3)),(('p',2),('p',3),('b',2),('b',3))]
ngen=0; ndiff=0
for a,b in it.product(marks0,marks1):
    ordinary=normal(a)*normal(b)
    assert eq(ordinary,normal(a+b)); ngen+=1
    # Literal Eq8 order has only the Grassmann permutation, not any contraction.
    p=[i for t,i in a+b if t=='p']; q=[i for t,i in a+b if t=='b']
    sign=(-1)**sum(t=='b' and u=='p' for k,(t,i) in enumerate(a+b) for u,j in (a+b)[k+1:])
    lit=sign*prod([U[i] for i in p]+[Ut[j] for j in q],Id)
    # Check it directly as J-relative integral map of the raw word.
    assert eq(lit,Ji*(sign*prod([c[i] for i in p],Id)*Cden*prod([cd[i] for i in q],Id))*J.H.inv()); ngen+=1
    if not eq(lit,ordinary): ndiff+=1
assert ndiff>0
# Word conjugation exact: untruncated raw M only finite pointwise C^-1 here.
count_word=0
Ci=Cden.inv()
for w in marks0+marks1+[x+y for x,y in it.product(marks0,marks1)]:
    p=[i for t,i in w if t=='p']; q=[i for t,i in w if t=='b']
    left=prod([c[i] for i in p],Id)*Cden*prod([cd[i] for i in q],Id)*Ci
    right=prod([c[i] for i in p],Id)*prod([Cden*cd[j]*Ci for j in q],Id)
    assert eq(left,right); count_word+=1
print(f"actual AP temporal projector/charge: {nc}; reverse kinetic/EOM/Pin identities: {nb}")
print(f"chronological coherent block signs: {ncoh}; actual inner/outer projector placements: {nproj}")
print(f"general even local source relative joint reordering: {ngen}; nonzero mixed CAR contacts: {ndiff}; pointwise word conjugation: {count_word}")
