"""Independent exact algebra/source checks for R132's native Ward fermion reduction."""
from pathlib import Path
from random import Random
from itertools import product
import hashlib, sympy as s
here=Path(__file__).resolve().parent
root=here.parent
pins={
'r129_research/ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
'r128_research/ward_vertex128.md':'6c1b1f213dc0521c8c80204fb595b68927b40798',
'r131_research/ward_bfermion_current131.md':'60b40158c920e289c5cba45b8865047b4947e3a6',
'r117_research/reverse117.md':'a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a',
'r117_research/sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'r118_research/outer118.md':'4f90a30ac9fc5f071d2188bc190eb44a8f000add',
'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
'r117_research/compatible_mixed117.md':'9aff0a1897561658168b71f0e4b404e18952a2f1',
'r132_leads/historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998',
'r131_leads/replay_repo/n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'r131_leads/replay_repo/archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5'}
for p,h in pins.items():
    name=Path(p).name
    cand=[here/name,root/p]
    if name=='covariant_translation_stress_dec09.md':
        cand += [here.parents[2]/'n1/research/overlap_adjoint_20261205'/name]
    elif name=='all_slab_majorana_transfer.md':
        cand += [here.parents[2]/'n1/research/continuum_20261124'/name]
    elif name=='source_transfer_theorem.md':
        cand += [here.parents[2]/'archive/dormant_routes/native_25_26/stage25_20261124'/name]
    path=next(x for x in cand if x.is_file())
    b=path.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p

rng=Random(13241)
Q=s.Rational
I=s.I
def eq(a,b):return all(s.expand(x)==0 for x in (a-b))
def ad(q):
    w,x,y,z=q
    return s.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
       [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
       [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
pool=[(1,0,0,0),(Q(1,2),Q(1,2),Q(1,2),Q(1,2)),(Q(3,5),Q(4,5),0,0),(Q(3,5),0,Q(-4,5),0),(Q(3,5),0,0,Q(4,5))]
eps=s.Matrix([[0,1],[-1,0]])
pvec=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
z=s.zeros(2); g0=s.diag(1,1,-1,-1)
gs=[s.BlockMatrix([[z,I*p],[-I*p,z]]).as_explicit() for p in pvec]
g5=g0*gs[0]*gs[1]*gs[2]
cspin=s.BlockMatrix([[z,eps],[eps,z]]).as_explicit()
kron=s.kronecker_product
d=12; nt=4; nsp=4; r=Q(2,9); kap=r/2
C=kron(cspin,s.eye(d));E=kron(eps,s.eye(d));Z=s.zeros(2*d);Id=s.eye(2*d)
coh=s.BlockMatrix([[Z,E],[Id,Z]]).as_explicit()
checks=0
for gamma,pauli in zip(gs,pvec):
    U=[];B=[];A=[];Ds=[]
    for t in range(nt):
        # One noncollapsed spatial direction, full non-Abelian adjoint and AP seam.
        T=s.zeros(d)
        for x in range(nsp):
            T[3*x:3*x+3,3*((x+1)%nsp):3*((x+1)%nsp)+3]=(1 if x<nsp-1 else -1)*ad(rng.choice(pool))
        assert eq(T*T.T,s.eye(d))
        U.append(T)
        b=s.eye(d)-kap*(T+T.T); B.append(kron(s.eye(2),b))
        A.append(I*kap*kron(eps*pauli,T-T.T))
        H=kron((s.eye(4)-gamma)/2,T)+kron((s.eye(4)+gamma)/2,T.T)
        Ds.append(s.eye(4*d)-r*H)
        assert eq(Ds[-1],s.BlockMatrix([[B[-1],-E*A[-1]],[-A[-1].H*E,B[-1]]]).as_explicit())
        checks+=2
    for u,v in ((0,1),(1,2),(2,3)):
        pu=s.diag(*[rng.randrange(-3,4) for _ in range(nsp)])
        pv=s.diag(*[rng.randrange(-3,4) for _ in range(nsp)])
        pu=kron(s.eye(2),kron(pu,s.eye(3)));pv=kron(s.eye(2),kron(pv,s.eye(3)))
        bu,bv=B[u],B[v];au,av=A[u],A[v]
        PB=pu*(bv-bu)+(bv-bu)*pv;PA=pu*(av-au)+(av-au)*pv;PF=pu*(av.H-au.H)+(av.H-au.H)*pv
        Dq=kron(s.eye(2),pu)*(Ds[v]-Ds[u])+(Ds[v]-Ds[u])*kron(s.eye(2),pv)
        actual=coh.T*C*Dq*coh
        expected=s.BlockMatrix([[PA,-PB],[PB,PF]]).as_explicit()
        assert eq(actual,expected);checks+=1
        phi=pu+pv;commu=bu*pu-pu*bu;commv=bv*pv-pv*bv
        assert eq(PB,phi*bv-bu*phi+commu+commv);checks+=1
        # Check exact cancellations without commuting left and right coefficient clocks.
        iu=bu.inv();iv=bv.inv()
        assert eq(iu*PB*iv,iu*phi-phi*iv+iu*(commu+commv)*iv);checks+=1
        for t,p in ((u,pu),(v,pv)):
            T=kron(s.eye(2),U[t]); f=T*p*T.T-p; V=(T.T*f-f*T)/2
            assert eq(B[t]*p-p*B[t],r*V);checks+=1
            # Both chronological outer signs agree after including the original -1/(4r).
            assert eq((B[t]*p-p*B[t])/(4*r),V/4) and eq(-V/4,-(B[t]*p-p*B[t])/(4*r))
            checks+=1
        # Real affine charge/γ_5 compatibility requires the backwards cut built by transpose;
        # in temporal gauge [nabla,H_sp] has equal *unprofiled* cut differences.
        delta=-(Ds[v]-Ds[u])/(2*r)
        assert eq(-C*delta.T*C,delta) and eq(delta.H,kron(g5,s.eye(d))*delta*kron(g5,s.eye(d)))
        checks+=2

# Noncommuting chronological operator fixtures: distinct raw derivative generators commute.
contact=0
mat=lambda n:s.Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])
for _ in range(36):
    Dx=kron(mat(2),s.eye(2));Dy=kron(s.eye(2),mat(2));W=mat(4);Z=mat(4)
    K=s.eye(4)+Dx+Dy+Dx*Dy
    K0=s.eye(4)+Dx;K1=s.eye(4)+Dy
    single=K0*(Dx*W+W*Dx)*K
    assert eq(single,K0*Dx*W*K+K0*W*K*Dx)
    joint=K0*(Dx*(Dy*W+W*Dy)+(Dy*W+W*Dy)*Dx)*K
    assert eq(joint,K0*(Dx*Dy*W+Dx*W*Dy+Dy*W*Dx+W*Dx*Dy)*K)
    ff=K0*W*K*Dx*Z*K1*Dy
    fp=K0*W*K*Dx*Dy*Z*K1
    pf=K0*Dx*W*K*Z*K1*Dy
    pp=K0*Dx*W*K*Dy*Z*K1
    assert eq(ff+fp+pf+pp,K0*(Dx*W+W*Dx)*K*(Dy*Z+Z*Dy)*K1)
    contact+=3

# Exact independent coefficient/differential test of the contact difference
# formula for arbitrary noncommuting matrix functions with mixed derivatives.
x,y=s.symbols('x y')
def pm():
    return s.Matrix(2,2,[(rng.randrange(-2,3)+rng.randrange(-2,3)*x+rng.randrange(-2,3)*y+
      rng.randrange(-2,3)*x*y) for _ in range(4)])
def deriv(V,j):return {a:m.diff(j) for a,m in V.items()}
def plus(*args):
    out={}
    for a in args:
        for d,m in a.items():out[d]=out.get(d,s.zeros(2))+m
    return out
def neg(A):return {d:-m for d,m in A.items()}
def mm(A,B):
    from math import comb
    out={}
    for (i,j),m in A.items():
        for (k,l),n in B.items():
            for a in range(i+1):
                for b in range(j+1):
                    d=(i-a+k,j-b+l)
                    out[d]=out.get(d,s.zeros(2))+comb(i,a)*comb(j,b)*m*n.diff(x,a).diff(y,b)
    return out
def mon(m):return {(0,0):m}
def comm(A,B):return plus(mm(A,B),neg(mm(B,A)))
def qop(V,L,j):
    d=(1,0) if j==x else (0,1)
    return plus(deriv(V,j),mm(V,{d:2*s.eye(2)}),neg(mm(V,mon(L))))
def deq(A,B):
    return all(eq(A.get(k,s.zeros(2)),B.get(k,s.zeros(2))) for k in A.keys()|B.keys())
cross=0
for _ in range(7):
    mx,my,lx,ly=pm(),pm(),pm(),pm()
    Mx,My=mon(mx),mon(my)
    Vx=qop(Mx,lx,x);Vy=qop(My,ly,y)
    lhs=qop(qop(plus(mm(My,Mx),deriv(My,x)),ly,y),lx,x)
    rhs=plus(mm(Vy,Vx),mm(deriv(Vy,x),Mx),qop(qop(deriv(My,x),ly,y),lx,x),
       neg(qop(mm(My,plus(deriv(Mx,y),comm(Mx,mon(ly)))),lx,x)))
    assert deq(lhs,rhs)
    cross+=1
print(f'PASS {len(pins)} authentic pins; {checks} native AP/spin/coefficient checks; {contact} exact chronological A checks; {cross} matrix differential contact identities')
