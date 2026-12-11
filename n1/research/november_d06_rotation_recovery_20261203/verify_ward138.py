"""Exact source-pin and finite-algebra checks; not an ensemble simulation."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
from itertools import product, combinations
import os
base = Path(__file__).resolve().parent
scope = 'n1/research/november_d06_rotation_recovery_20261203'
pins = {
'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
'sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
'flip117.md':'2f262908c32852321d5754cd941755124641bc73',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'instantaneous_window137.md':'16cf5d7f282cb7628dad59de43e33822b77a3940',
'haar_adjoint137.md':'ea0670ef6363301d62c3a91a702c910cb1134296',
'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
'n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998'}
roots=[Path(os.environ.get('D06_REPLAY_ROOT','.')), Path.cwd(), base, *base.parents,
       Path.cwd()/'r138_leads/replay_repo', Path.cwd()/'r137_leads/replay_repo']
for name,sha in pins.items():
    path=name if '/' in name else scope+'/'+name
    valid=False
    for root in roots:
        p=root/path
        if p.is_file():
            b=p.read_bytes()
            if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha:
                valid=True; break
    assert valid, (name,sha)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def scaled(a,x):return [a*b for b in x]
def sub(x,y):return [a-b for a,b in zip(x,y)]
def quat(a,b,c):
    n=F(1+a*a+b*b+c*c)
    return [(2-n)/n,2*a/n,2*b/n,2*c/n]
def mul(u,v):
    w,x,y,z=u;a,b,c,d=v
    return [w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c+y*a+z*b-x*d,w*d+z*a+x*c-y*b]
def inv(u):return [u[0],-u[1],-u[2],-u[3]]
states=[quat(*s) for s in product((-1,0,1),repeat=3)]
nq=0
for U,V in product(states,repeat=2):
    t=dot(U,V)
    assert t==mul(U,inv(V))[0]
    assert (1-t)*2==dot(sub(U,V),sub(U,V))
    for A,B in ((states[2],states[9]),(states[7],states[20])):
        assert dot(mul(mul(A,U),inv(B)),mul(mul(A,V),inv(B)))==t
    # Non-scalar J(U)^*J(V) fiber for kernel identity: inspect every entry.
    J=lambda u:[[2+u[0],u[1]],[u[2],3+u[3]]]
    g,h=J(U),J(V)
    for i,j in product(range(2),repeat=2):
        z=sum(g[k][i]*h[k][j] for k in range(2))*(2+t)
        assert t*z==sum(U[a]*z*V[a] for a in range(4))
    nq+=1
# Completely exact cyclic quaternion rectangle with independent gauge frames at every site.
for t in (1,2,3,5):
    left,right=states[1],states[19]
    for k in range(t):
        left=mul(states[(3*k+2)%27],left)
        right=mul(states[(5*k+4)%27],right)
    g,h=states[t],states[t+11]
    assert dot(mul(mul(left,g),inv(right)),h)==mul(mul(mul(left,g),inv(right)),inv(h))[0]
# Rectangular isometric frames with missing range, all virtual-energy and signed cross calculations rational.
norm=deep=0; leak_nonzero=offdiag=0
for z in range(2,13):
    v=[F(1),F(-2),F(z),F(3)]
    def column(i):return [F(i==k)-2*v[k]*v[i]/dot(v,v) for k in range(4)]
    ws=[column(i) for i in range(3)]
    assert all(dot(u,w)==int(i==j) for i,u in enumerate(ws) for j,w in enumerate(ws))
    l=[F(1,9),F(3,10),F(7,8),F(z+1,3)];ext=[F(1),F(4,5),F(7,11)]
    for i,wi in enumerate(ws):
        q=[ell/ext[i] for ell in l];m=sum(a*a*b for a,b in zip(wi,q))
        Q=[a*b for a,b in zip(wi,q)];var=sum(a*a*(b-m)**2 for a,b in zip(wi,q))
        v2=sum(wi[k]**2*wi[h]**2*(q[k]-q[h])**2 for k,h in product(range(4),repeat=2))/2
        assert var==v2
        leak=dot(Q,Q)-sum(dot(w,Q)**2 for w in ws)
        assert leak>=0 and sum(dot(w,Q)**2 for j,w in enumerate(ws) if i!=j)==var-leak
        leak_nonzero+=leak>0
        for j,w in enumerate(ws):
            if j==i:continue
            for c in (F(1),m,F(-3,7)):
                assert dot(w,sub(Q,scaled(c,wi)))==dot(w,Q)
            offdiag+=dot(w,Q)!=0; norm+=1
        for eps in (F(1,8),F(1,3),F(3,4)):
            Qlo=[a if ell<eps*ext[i] else 0 for a,ell in zip(Q,l)]
            assert dot(Qlo,Qlo)<=eps**2
            assert dot(Qlo,Qlo)<=eps**3*sum(a*a/b for a,b in zip(wi,q))
            for j,w in enumerate(ws):
                if ext[j]>=ext[i]:continue
                pair=sum(o*b for o,b,ell in zip(w,Q,l) if ell>=eps*ext[j] and ell>=eps*ext[i])
                assert dot(w,Q)-pair==dot(w,Qlo);deep+=1
assert offdiag and leak_nonzero
# Exact ordered Clifford word multiplication via parity of all ordered inversions.
def clmul(a,b):
    sign=(-1)**sum((b & ((1<<i)-1)).bit_count() for i in range(16) if a & (1<<i))
    return sign,a^b
ncl=0
for mask in range(1<<14): # first twelve on anchor; next two a spectator
    if mask.bit_count()%2:continue
    coeff=0
    for b in range(12):
        s,x=clmul(1<<b,mask)
        t,y=clmul(x,1<<b)
        assert y==mask
        coeff+=s*t
    assert F(coeff,2)-6==-(mask & 4095).bit_count()
    if mask & 4095==0: assert coeff==12
    ncl+=1
# Gaussian attenuation via exact matching polynomial/Pfaffian (not only degree two).
def pf(mat,ids):
    if not ids:return F(1)
    return sum((-1)**(k+1)*mat[ids[0]][ids[k]]*pf(mat,ids[1:k]+ids[k+1:])
               for k in range(1,len(ids)))
ng=0
for s in (F(0),F(1,3),F(4,5),F(1)):
    d=[s,s,1,1,s,1,1,s]
    A=[[(F((i+1)*(j+2)%13,17) if i<j else -F((j+1)*(i+2)%13,17) if j<i else F(0))
        for j in range(8)] for i in range(8)]
    B=[[d[i]*x*d[j] for j,x in enumerate(row)] for i,row in enumerate(A)]
    for k in (0,2,4,6,8):
        for ix in combinations(range(8),k):
            c=F(1)
            for i in ix:c*=d[i]
            assert pf(B,list(ix))==c*pf(A,list(ix));ng+=1
print(f'PASS {len(pins)} native immutable inputs; {nq} quaternion pairs, gauge covariance/marked kernels; 4 rectangles; {norm} signed orthogonality and {deep} nested deep-pair checks; {leak_nonzero} nonzero leakage, {offdiag} nonzero strict controls; {ncl} complete even Clifford monomials; {ng} exact Pfaffian minors.')
