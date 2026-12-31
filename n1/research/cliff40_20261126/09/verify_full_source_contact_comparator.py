"""Exact full exterior source correction and normalized Wick fixtures."""
from fractions import Fraction as F
from random import Random
from functools import lru_cache
from pathlib import Path
import runpy, sympy as sp
r=Random(89273)

def add(A,B):
    C=A.copy()
    for k,v in B.items():
        C[k]=C.get(k,0)+v
        if not C[k]: del C[k]
    return C
def neg(A): return {k:-v for k,v in A.items()}
def scale(c,A): return {k:c*v for k,v in A.items() if c*v}
@lru_cache(None)
def sign(a,b):
    if a&b:return 0
    return (-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if (a>>i)&1)
def mul(A,B):
    out={}
    for a,x in A.items():
        for b,y in B.items():
            e=sign(a,b)
            if e: out[a|b]=out.get(a|b,0)+e*x*y
    return {k:v for k,v in out.items() if v}
def var(i): return {1<<i:sp.Rational(1)}
def lin(M,vs):
    return [sum_poly(scale(M[i,j],vs[j]) for j in range(M.cols)) for i in range(M.rows)]
def sum_poly(L):
    out={}
    for x in L: out=add(out,x)
    return out
def bil(v,M,w):
    return sum_poly(scale(M[i,j],mul(v[i],w[j])) for i in range(M.rows) for j in range(M.cols) if M[i,j])
def wick_factory(G,ns):
    @lru_cache(None)
    def pair(mask):
        if mask==0:return sp.Rational(1)
        ids=[i for i in range(G.rows) if mask>>i&1]
        if len(ids)%2:return sp.Rational(0)
        i=ids[0]; z=0
        for n,j in enumerate(ids[1:]):
            z+=(-1)**n*G[i,j]*pair(mask^(1<<i)^(1<<j))
        return z
    def evaluate(P):
        out={}
        for k,v in P.items():
            e=k&((1<<ns)-1);m=k>>ns
            out[e]=out.get(e,0)+v*pair(m)
        return {k:v for k,v in out.items() if v}
    return evaluate

C=sp.Matrix([[0,1],[-1,0]])
Cf=sp.diag(C,C)
mat_checks=0; exterior_checks=0; wick_checks=0; singular=0
for L in (9,81):
    a=sp.Rational(2,L-1);d=sp.Rational(L-3,2*L);root=sp.sqrt(L)
    for j in range(25):
        # Actual charge relation and Q intertwiner, but smaller finite
        # matrices for exact algebra. Include singular unpinned controls.
        Q=sp.BlockMatrix([[C**0, sp.Rational(r.randrange(-3,4),2)*C**0]]).as_explicit()
        if j%5==0:
            DW=sp.diag(0,0,2,2); singular+=1
        else:
            skew=sp.zeros(4)
            for i in range(4):
                for k in range(i+1,4):
                    skew[i,k]=sp.Rational(r.randrange(-4,5),3)
                    skew[k,i]=-skew[i,k]
            DW=4*sp.eye(4)+Cf.inv()*skew
        assert DW.T*Cf==Cf*DW and Q*Cf==C*Q
        def blob(s):
            M=DW+s*Q.T*Q; inv=M.inv()
            G=inv*Cf.inv();T=root*s*inv*Q.T;D=L*s*(sp.eye(2)-s*Q*inv*Q.T)
            assert G.T==-G and (C*D).T==-C*D
            return G,T,D
        G1,T1,D1=blob(1);Ga,Ta,Da=blob(a)
        R=sp.eye(2)+d*D1
        assert Ta==T1*R.inv() and T1-Ta==d*T1*Da==d*Ta*D1
        assert Ga-G1==d*T1*C.inv()*Ta.T==d*Ta*C.inv()*T1.T
        assert D1-Da==d*D1*Da
        mat_checks+=1
        # Arbitrary source rows including offsite/mixed tags.
        M=sp.Matrix(3,4,[sp.Rational(r.randrange(-4,5),2) for _ in range(12)])
        chi=[var(i) for i in range(2)];eta=[var(i+2) for i in range(3)]
        def exponent(G,T,D):
            return sum_poly([scale(-sp.Rational(1,2),bil(chi,C*D,chi)),bil(eta,M*T,chi),
                             scale(-sp.Rational(1,2),bil(eta,M*G*M.T,eta))])
        E1,Ea=exponent(G1,T1,D1),exponent(Ga,Ta,Da)
        q1=[add(x,y) for x,y in zip(lin(D1,chi),lin(C.inv()*T1.T*M.T,eta))]
        qa=[add(x,y) for x,y in zip(lin(Da,chi),lin(C.inv()*Ta.T*M.T,eta))]
        assert add(E1,neg(Ea))==scale(-d/2,bil(q1,C,qa));exterior_checks+=1
        # Rational rescaling of the symmetric sqrt(d) auxiliary map:
        # use d*T1 on alpha and Ta on beta, identical cross covariance.
        Gaux=sp.BlockMatrix([[sp.zeros(2),-C.inv()/2],[-C.inv()/2,sp.zeros(2)]]).as_explicit()
        Big=sp.diag(Ga,Gaux)
        A=sp.BlockMatrix([[sp.eye(4),d*T1,Ta]]).as_explicit()
        assert A*Big*A.T==G1
        shift=[add(x,y) for x,y in zip(lin(T1,chi),lin(-G1*M.T,eta))]
        ns=5
        old=[add(var(ns+i),shift[i]) for i in range(4)]
        new=[add(x,y) for x,y in zip(lin(A,[var(ns+i) for i in range(8)]),shift)]
        eval_old=wick_factory(G1,ns);eval_new=wick_factory(Big,ns)
        for m in range(16):
            f={0:sp.Rational(1)};g=f
            for i in range(4):
                if m>>i&1: f=mul(f,old[i]);g=mul(g,new[i])
            assert eval_old(f)==eval_new(g);wick_checks+=1
print('Exact charge/source map matrices:',mat_checks,'singular unpinned subset:',singular,flush=True)
print('Full odd exponent fee / all shifted Wick monomials:',exterior_checks,wick_checks,flush=True)

# Actual flat one-time-axis AP root coefficients, exact cyclotomic fields.
Field=runpy.run_path(str(Path(__file__).with_name('verify_direct_reference_contact.py')))['Field']
for L in (3,9):
    f=Field(8*L);O,Z=f.O,f.Z
    e=range(-(L-1)//2,(L-1)//2+1)
    weights=[f.f(L,3+8*l) for l in e]
    assert sum(weights,Z)==O and sum((f.mul(w,w) for w in weights),Z)==O
    coarse=[Z,Z,Z];root_mat=[Z,Z,Z]
    for l,u in zip(e,weights):
        k=3+8*l;W=O-f.cos(k);v=f.inv_cliff(W,Z,f.sin(k))
        assert v[0]==O.mul_ground(sp.Rational(1,2))
        for i,x in enumerate(v):
            coarse[i]+=f.mul(f.mul(u,u),x)
            root_mat[i]+=f.mul(u,x).mul_ground(sp.Rational(1,L**2))
    assert root_mat[0]==O.mul_ground(sp.Rational(1,2*L**2))
    assert root_mat[1]==Z and coarse[1]==Z
    for x in (coarse+root_mat): assert f.conj(x)==x
    print('Exact AP root Fourier sum at L=',L,'aliases=',L,flush=True)
