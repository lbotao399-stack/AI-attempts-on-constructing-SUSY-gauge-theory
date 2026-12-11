"""Actual finite Gaussian Cholesky fixtures, exact rational/complex arithmetic; not a Wilson spectral proof."""
from pathlib import Path
from hashlib import sha1
from math import comb
from fractions import Fraction as F
import sympy as S
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
roots=[here.parents[2]] if here.name==scope.name else [here.parent/f'r{n}_leads/replay_repo' for n in (140,139,138,137)]
pins={
 'n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b','flip117.md':'2f262908c32852321d5754cd941755124641bc73',
 'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
 'singlet138.md':'6d3cf21eeef72a772bed94a2976e079038d2b672','ward_leakage138.md':'50ef85b2474b28eb04dc512af7a6663869a680e5',
 'center_force139.md':'1f3cf7977edfb10b4c7945e0c593eaf563a58fca','lift_mgf_candidate.md':'e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4','charged_mesoscopic137.md':'891d0baf63845a5d838e544841233a2fbc67d139',
 'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916','haar_adjoint137.md':'ea0670ef6363301d62c3a91a702c910cb1134296'}
for name,expected in pins.items():
    paths=[root/(name if '/' in name else scope/name) for root in roots]
    if '/' not in name:
        paths += [here/name]+[here.parent/f'r{n}_research'/name for n in (139,138,137,135,117,113,107,97)]
    assert any((buf:=p.read_bytes()) and sha1(b'blob '+str(len(buf)).encode()+b'\0'+buf).hexdigest()==expected for p in paths if p.is_file()),name

I=S.I; M=S.Matrix; rat=S.Rational; dF=4; Z=S.zeros(dF)
def simp(x): return x.applyfunc(S.simplify)
def eq(a,b): return simp(a-b)==S.zeros(a.rows,a.cols)
def cm(k):
    m=Z.copy()
    for mask in range(dF):
        if mask&(1<<k):m[mask^(1<<k),mask]=(-1)**((mask% (1<<k)).bit_count())
    return m
cs=[cm(0),cm(1)]; cds=[c.H for c in cs]
def lin(A,ops):return [sum((A[u,v]*ops[v] for v in range(2)),Z) for u in range(2)]
def bil(ops,A,ops2):return sum((ops[u]*A[u,v]*ops2[v] for u in range(2) for v in range(2)),Z)
def star_sym(m):return (m+m.H)/2
def gamma(Q):
    out=Z.copy();out[0,0]=1;out[1:3,1:3]=Q;out[3,3]=Q.det();return out
def dgamma(Q,Qp):
    out=Z.copy();out[1:3,1:3]=Qp;out[3,3]=(Q.det()*(Q.inv()*Qp).trace());return out
n=0
for t in [1,2,3,4]:
    H=M([[1+rat(t,10),rat(1,5)],[rat(1,5),1+rat(1,t+4)]])
    Hp=M([[rat(1,3),rat(-t,7)],[rat(-t,7),rat(1,11)]])
    B=H.inv()**2
    Bp=-H.inv()*Hp*B-B*Hp*H.inv()
    A=(rat(1,t+1)+I/3)*M([[0,1],[-1,0]])
    Ap=(rat(1,7)-I*t/5)*M([[0,1],[-1,0]])
    assert B*Bp!=Bp*B
    sr=rat(t+1,2*t+1);r=sr**2;Q=sr*H;Qp=sr*Hp
    # Two modes: pair generator squares to zero, L=1-Y exactly.
    L=S.eye(dF)-bil(cs,A,cs)/(2*r);Lp=-bil(cs,Ap,cs)/(2*r)
    fac=1/H.det();fp=-fac*(H.inv()*Hp).trace()
    J=fac*L*gamma(Q);Jp=fp*L*gamma(Q)+fac*Lp*gamma(Q)+fac*L*dgamma(Q,Qp)
    Fp=Jp*J.H+J*Jp.H;Ji=simp(J.inv())
    Dref=simp(Ji*Fp*Ji.H/2);ds=lin(H,cs);dd=lin(H,cds)
    O=[(a-b)/(2*sr) for a,b in zip(lin(B-r*S.eye(2),dd),lin(A,ds))]
    V=[(a-b)/(2*sr) for a,b in zip(lin(Bp,dd),lin(Ap,ds))]
    for k in range(2):
        assert eq((Ji*cds[k]*J-J.H*cds[k]*Ji.H)/2,O[k])
        assert eq((Ji*cs[k]*J-J.H*cs[k]*Ji.H)/2,-O[k].H)
        for l in range(2):assert eq(ds[k]*dd[l]+dd[l]*ds[k],(H**2)[k,l]*S.eye(dF))
    assert eq(Dref,sr*star_sym(sum((ds[k]*V[k] for k in range(2)),Z)))
    assert eq(Dref,bil(ds,Bp,dd)/2-star_sym(bil(ds,Ap,ds))/2)
    assert not eq(Dref,-bil(dd,Bp,ds)/2-star_sym(bil(ds,Ap,ds))/2) # omitting det fails
    assert not eq(Dref,bil(ds,Bp,dd)/2+star_sym(bil(ds,Ap,ds))/2)
    op=sum((o*o.H+o.H*o for o in O),Z)
    exact=((B-r*S.eye(2))**2*B.inv()+A*B.inv()*A.H).trace()/(4*r)
    assert eq(op,exact*S.eye(dF))
    T=M([[7,0,2,0],[0,3,0,I],[2,0,9,0],[0,-I,0,4]])
    comm=lambda a,b:a*b-b*a
    for s in (1,2):
        v=T**s
        delta=sum((comm(o.H,comm(v,o))+comm(o,comm(v,o.H)) for o in O),Z)
        assert eq(2*sum((o.H*v*o+o*v*o.H for o in O),Z),delta+v*op+op*v)
    n+=1
eps=M([[0,1],[-1,0]])
for sig in [M([[0,1],[1,0]]),M([[0,-I],[I,0]]),S.diag(1,-1)]:
    spin=I*eps*sig
    assert spin.T==spin and spin*spin.H==S.eye(2)
    ds=lin(rat(7,5)*S.eye(2),cs);dd=[a.H for a in ds];ss=lin(spin,ds)
    p=[d+s for d,s in zip(dd,ss)];m=[d-s for d,s in zip(dd,ss)]
    for i in range(2):
        for j in range(2):
            assert eq(p[i]*m[j].H+m[j].H*p[i],Z)
            assert eq(p[i]*p[j].H+p[j].H*p[i],(2*rat(7,5)**2*int(i==j))*S.eye(4))
ct=0
for den in (8,13,16):
    for num in range(-den,den+1):
        c=F(num,den);z=1-c*c
        for ell in (0,1,2,6,18):
            p=sum(F(comb(2*k,k),4**k)*z**k for k in range(ell+1))
            g=c*p
            assert abs(g)<=1 and abs(g)>=abs(c)
            if c:assert 1-abs(g)<=z**(ell+1)/(c*c)
            ct+=1
print(f'{len(pins)} pins; {n} independent differentiated complex Fock Cholesky fixtures with noncommuting B jets and sign/determinant countercontrols; 3 native Pauli polarization pairs; {ct} exact bounded polynomial checks')
