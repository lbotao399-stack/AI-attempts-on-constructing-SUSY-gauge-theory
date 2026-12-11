"""Exact finite components, not a Wilson ensemble simulation."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib, os
here=Path(__file__).resolve().parent
pins={'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'haar_adjoint137.md':'ea0670ef6363301d62c3a91a702c910cb1134296',
'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916'}
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
for name,sha in pins.items():
    dirs=[here, Path.cwd()/'r114_research',
          Path(os.environ.get('D06_REPLAY_ROOT','.'))/scope, Path.cwd()/'r138_leads/replay_repo'/scope,
          Path.cwd()/'r137_leads/replay_repo'/scope]
    ok=False
    for d in dirs:
        p=d/name
        if p.is_file():
            b=p.read_bytes()
            if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha:
                ok=True;break
    assert ok,(name,sha)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def plus(x,y):return [a+b for a,b in zip(x,y)]
def minus(x,y):return [a-b for a,b in zip(x,y)]
def scale(z,x):return [z*a for a in x]
def qvec(a,b,c):
    n=F(1+a*a+b*b+c*c);return [(2-n)/n,2*a/n,2*b/n,2*c/n]
def mul(u,v):
    w,x,y,z=u;a,b,c,d=v
    return [w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c+y*a+z*b-x*d,w*d+z*a+x*c-y*b]
def frame(u,left):
    E=[[F(i==j) for i in range(4)] for j in range(1,4)]
    return [u]+[mul(e,u) if left else mul(u,e) for e in E]
states=[qvec(*s) for s in product(range(-1,2),repeat=3)]
frames=derivs=0
for u,left in product(states,(True,False)):
    R=frame(u,left)
    assert all(dot(a,b)==(i==j) for i,a in enumerate(R) for j,b in enumerate(R))
    for v in states:
        cs=[dot(x,v) for x in R]; assert dot(cs,cs)==1
        recon=[sum(a*x[k] for x,a in zip(R,cs)) for k in range(4)]
        assert recon==v
        # Signed tangent difference on the exact unit-quaternion rational curve p(t).
        # (1+(t/4)^2)(t(u_+(t),v)-t(u_-(t),v)) = t (tau_a.v) exactly.
        for a,tau in enumerate(R[1:],1):
            t=F(2,3);den=1+(t/4)**2
            p=[F(1-(t/4)**2)/den]+[F(i==a)*t/2/den for i in range(1,4)]
            pi=[p[0]]+[-x for x in p[1:]]
            up,um=(mul(p,u),mul(pi,u)) if left else (mul(u,p),mul(u,pi))
            assert den*(dot(up,v)-dot(um,v))==t*dot(tau,v);derivs+=1
        frames+=1
# Finite physical basis for matched λ_i = l_i². b_e,b_f Hermitian; build correlated
# nontrivial radial and three tangential output columns for both links. Rotate each
# back to its own raw frame; then pair at x; distinct links cannot be orthogonalized independently.
sq=bad=radial=0
for z in range(1,10):
    β=F(z+2); δ=3/(2*β);ls=[F(1),F(z+2,z+3),F(1)]
    dim=3
    ef=[frame(states[(2*z+1)%27],True),frame(states[(5*z+3)%27],False)]
    bs=[[[F(2+(i+j+2)*(m+z+1),z+1) for j in range(dim)] for i in range(dim)] for m in range(2)]
    def V(m,i):
        raw=[[ls[k]/ls[i]*bs[m][k][i] for k in range(dim)]]+[
           [F(1+(m+2)*(i+1)*(a+1)+k, z+a+1) for k in range(dim)] for a in range(3)]
        return [[sum(ef[m][d][α]*raw[d][k] for d in range(4)) for k in range(dim)] for α in range(4)]
    def components(m,i):
        v=V(m,i);return [[sum(ef[m][a][α]*v[α][k] for α in range(4)) for k in range(dim)] for a in range(4)]
    def S(i):
        ae,af=components(0,i),components(1,i)
        return [plus(a,b) for a,b in zip(ae,af)]
    for i,j in product(range(dim),repeat=2):
        S_i,S_j=S(i),S(j)
        ei=[F(i==k) for k in range(dim)];ej=[F(j==k) for k in range(dim)]
        ch=(ls[j]/ls[i]+ls[i]/ls[j])/2
        b=bs[0][j][i]+bs[1][j][i]
        assert dot(ej,S_i[0])+dot(S_j[0],ei)==2*ch*b
        tang=β**2/4*sum(dot(a,d) for a,d in zip(S_i[1:],S_j[1:]))
        lhs=tang/(4*β)+F(3,16)*ch*b
        rhs=β/16*(sum(dot(a,d) for a,d in zip(S_i,S_j))-
                   dot(minus(S_i[0],scale(δ,ei)),minus(S_j[0],scale(δ,ej)))+δ**2*F(i==j))
        assert lhs==rhs
        wrong=β/16*(sum(dot(a,d) for a,d in zip(S_i,S_j))-
                   dot(plus(S_i[0],scale(δ,ei)),plus(S_j[0],scale(δ,ej)))+δ**2*F(i==j))
        bad+=wrong!=lhs; sq+=1
    for N in (2,3,10):
        l=[s*s for s in ls]
        b=bs[0]
        hot=sum(l[i]**(N-1)*l[j]*(b[i][j]-F(i==j))**2 for i,j in product(range(dim),repeat=2))
        bare=sum(l[i]**N*(b[i][j]-F(i==j))**2 for i,j in product(range(dim),repeat=2))
        assert hot<=bare;radial+=1
assert bad==sq
print(f'PASS {len(pins)} immutable sources; {frames} left/right quaternion frames and {derivs} exact Cayley directional derivatives; {sq} genuine-coefficient two-edge completed-square checks, {bad} wrong-shift controls, {radial} thermal radial AM-GM sums.')
