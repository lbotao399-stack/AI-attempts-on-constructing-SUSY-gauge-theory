"""Exact local original-clover sign and finite matrix AP Gram replay.
Uses a finite sampling of Wilson link kernels for the matrix fixture, not full Haar integration.
"""
from itertools import product, combinations
import sympy as s
Q=s.Rational; ii=s.I
I=s.eye
mzero=lambda A: all(s.expand(x)==0 for x in A)
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-ii],[ii,0]]),s.diag(1,-1)]
G=[s.kronecker_product(p[2],I(2))]+[s.kronecker_product(p[0],a) for a in p]
C=G[2]; R=-C*G[0]
sn=[-1,1,1,1]
for mu in range(4):
    assert mzero(sn[mu]*G[mu].conjugate()*R-R*G[mu])
for mu,nu in combinations(range(4),2):
    blade=G[mu]*G[nu]
    assert mzero(sn[mu]*sn[nu]*blade.conjugate()*R-R*blade)
assert mzero(G[0].conjugate()*R+R*G[0])
print('4 gamma, 6 complete clover blade, and one Gamma0 temporal-current reflection identities')

# Four clover leaves in open temporal gauge, noncommuting SU(2) matrices available.
links=[I(2),ii*p[0],ii*p[1],ii*p[2],Q(3,5)*I(2)+ii*Q(4,5)*p[0]]
def children(an,out):
    up,u,dn=an
    return (up*u.H,u*dn.H) if out else (u.H*up,dn.H*u)
for tris in product(links,repeat=3):
    for orient in [False,True]:
        orig=children(tris,orient)
        ref=children(tuple(reversed(tris)),orient)
        assert all(mzero(A-B.H) for A,B in zip(ref,reversed(orig)))
print('250 exact incoming/outgoing temporal clover leaf-swap cases')

# Two canonical modes; L=e^R (det b Gamma(b^-1))^1/2 in two sampled fields.
c=[]
for a in [0,1]:
    M=s.zeros(4)
    for x in range(4):
        if x>>a&1:
            M[x^(1<<a),x]=(-1)**((x&((1<<a)-1)).bit_count())
    c.append(M)
L=[]; F=[]; bs=[]
for k in [0,1]:
    V=s.Matrix([[Q(3,5),-Q(4,5)],[Q(4,5),Q(3,5)]]) if k==0 else s.Matrix([[Q(5,13),-Q(12,13)],[Q(12,13),Q(5,13)]])
    b=V*s.diag(1,4)*V.T
    M12=V*s.diag(2,1)*V.T
    L0=(I(4)+(Q(2,7)+Q(k,5))*c[0]*c[1])*s.diag(2,M12,1)
    f=L0*L0.T
    L.append(L0); F.append(f); bs.append(b)
    for i,j in product(range(2),repeat=2):
        a=(c[i]*f)*f.inv()*(f*c[j].T)
        assert a==c[i]*f*c[j].T
        a=-(c[i]*f*c[j].T)-(f*c[j].T)*f.inv()*(c[i]*f)
        assert a==-b.inv()[i,j]*f
print('8 exact coherent collisions with full pairing and non-diagonal b')

# Wilson positive scalar kernel on {I, i sigma1}; q=1 on diagonal and q=0 off diagonal, beta=log 2.
K=s.kronecker_product(s.Matrix([[1,Q(1,2)],[Q(1,2),1]]),I(4))
Kf=s.kronecker_product(s.Matrix([[0,-Q(1,2)],[Q(1,2),0]]),I(4))
LS=s.diag(*L)
AS=s.diag(*F)
T=LS.T*K*LS
assert T==T.T and T.det()>0
H=s.diag(*(c[0]*f for f in F)); Ht=s.diag(*(f*c[0].T for f in F))
E_f=LS.T*Kf*H*K*LS
E_p=LS.T*K*H*Kf*LS
Efr=-LS.T*K*Ht*Kf*LS
Epr=-LS.T*Kf*Ht*K*LS
assert E_f.T==Efr and E_p.T==Epr
assert E_f.T!= -Efr
J=E_f+E_p
Jr=Efr+Epr
assert J.T==Jr
O=LS.inv()*s.diag(*(f*c[1].T for f in F))*LS.T.inv()
Or=LS.inv()*s.diag(*(c[1]*f for f in F))*LS.T.inv()
assert O.T==Or
# Actual reversed equal-time source was bar psi_j psi_i, not the product of half-conjugated marks.
Vpin=LS.inv()*s.diag(*(-c[0]*f*c[1].T for f in F))*LS.T.inv()
Vref=LS.inv()*s.diag(*(-c[1]*f*c[0].T for f in F))*LS.T.inv()
assert Vpin.T==Vref
assert Vpin!= (LS.inv()*s.diag(*(f*c[1].T for f in F))*LS.T.inv())*(LS.inv()*s.diag(*(c[0]*f for f in F))*LS.T.inv())
# Half circle: two odd marks separated by positive powers and one equal-slice collision mark.
A=T*Vpin*T*O*T*J*T
Ar=T*Jr*T*Or*T*Vref*T
assert Ar==A.T
tr=lambda A:s.trace(A)
assert tr(Ar*A)==sum(x*x for x in A)>0
wrong=T*Vref*T*Or*T*Jr*T
assert tr(wrong*A)!=tr(Ar*A)
par=s.diag(1,-1,-1,1,1,-1,-1,1)
assert par*T==T*par and par*J==-J*par and par*O==-O*par
assert tr(T**12)!=tr(par*T**12)
print('exact AP half-circle reflection with two distinct odd marks, one collision, and wrong-order/supertrace fail controls')

# Independent literal one-mode Berezin control of odd words, both reflected odd pins,
# and a coincident bar psi psi. Use indices -n+1,...,n, so AP wrap is at the far cut.
for odd in [0,1]:
    n=5; nt=2*n+odd; b=Q(5,3); coords=list(range(1-n-odd,n+1))
    D=b*I(nt)
    for j in range(nt-1):
        D[j,j+1]=-1
    D[nt-1,0]=1
    Z=D.det(); Di=D.adjugate()/Z
    assert Z==b**nt+1
    def berezin(word):
        psi=[coords.index(t) for v,t in word if v=='a']
        bar=[coords.index(t) for v,t in word if v=='d']
        if len(psi)!=len(bar):
            return 0
        inv=sum(v=='d' and u=='a' for j,(v,_) in enumerate(word) for u,_ in word[j+1:])
        k=len(psi)
        return (-1)**(inv+k*(k-1)//2)*Di.extract(psi,bar).det()
    def theta(w):
        return [('d' if v=='a' else 'a',-t) for v,t in reversed(w)]
    ac=s.Matrix([[0,1],[0,0]])/s.sqrt(b)
    mp={'a':ac,'d':ac.T,'da':-s.diag(1/b,0),'ad':s.diag(1/b,0)}
    Tr=s.diag(b,1)
    def amp(w):
        terms=[]
        for v,t in w:
            if terms and terms[-1][1]==t:
                terms[-1]=(terms[-1][0]+v,t)
            else:
                terms.append((v,t))
        A=I(2); prev=0
        for v,t in terms:
            A=A*Tr**(t-prev)*mp[v];prev=t
        return A*Tr**(n+Q(odd,2)-prev)
    test=[
        [('a',1)], [('d',1)],
        [('a',1),('d',2)],
        [('a',1),('d',2),('d',3),('a',3)],
        [('d',1),('a',2),('a',3),('d',3)],
        [('d',2),('a',2)]]
    for u,v in product(test,repeat=2):
        assert s.simplify(berezin(theta(u)+v)-tr(amp(u).T*amp(v))/Z)==0
    assert berezin(theta(test[3])+test[3])>0
print('72 independent AP Berezin/Gram comparisons at both integer and link far cuts, including a same-time collision')
