"""Independent exact graph-domain/Casimir insertion controls for R137.
Finite matrix controls do not reproduce the original signed Wilson law.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random

here = Path(__file__).resolve().parent
scope = 'n1/research/november_d06_rotation_recovery_20261203'
pins = {
    'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
    'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
    'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
    'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
    'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
    'charged_gram136.md':'e6219c249cee8ee7da9c8d82ed39b19a4d770c14',
}
for n,h in pins.items():
    paths=(here/n,here.parent/'r136_research'/n,here.parent/'r136_leads/replay_repo'/scope/n)
    assert any(p.is_file() and (lambda b:sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest())(p.read_bytes())==h for p in paths),n

def dot(a,b):return sum(x*y for x,y in zip(a,b))
# SU(2) left normalized generator q -> e_a q / 2.
def qmul(a,b):
    t,x,y,z=a; r,i,j,k=b
    return [t*r-x*i-y*j-z*k,t*i+x*r+y*k-z*j,t*j-x*k+y*r+z*i,t*k+x*j-y*i+z*r]
ncas=0; nnegative=0
for v in product(range(-2,3),repeat=3):
    r=sum(x*x for x in v)
    q=[F(1-r,1+r)]+[F(2*x,1+r) for x in v]
    assert dot(q,q)==1
    D=[]; DD=[]
    for a in (1,2,3):
        e=[F(i==a,2) for i in range(4)]
        D.append(qmul(e,q)[0]); DD.append(qmul(e,qmul(e,q))[0])
    for beta in (F(1),F(3,2),F(5),F(13)):
        R=sum(-beta*v-beta**2*u*u for u,v in zip(D,DD))
        assert R==3*beta*q[0]/4-beta**2*(1-q[0]**2)/4
        assert abs(R)<=3*beta/4+beta**2/4
        nnegative+=R<0
        ncas+=1

# Fixed finite rectangular O with arbitrary non-diagonal source graph bound
# R_c=OO*+E*E. No fake commuting of R with charged powers.
rng=Random(12371)
ntrace=0; npair=0
for rep in range(12):
    lam=[F(1),F(6,7),F(4,5)]
    mu=[F(2,3),F(7,8),F(3,10),F(1,2)]
    O=[[F(rng.randint(-4,4),rng.randint(1,5)) for _ in lam] for _ in mu]
    E=[[F(rng.randint(-5,5),rng.randint(1,5)) for _ in mu] for _ in range(3)]
    R=[[dot(O[k],O[l])+sum(e[k]*e[l] for e in E) for l in range(len(mu))] for k in range(len(mu))]
    for N in (8,12,16):
      Z=sum(x**N for x in lam)
      for t in range(1,N//2):
        B=F(0); T=F(0)
        for i,li in enumerate(lam):
            v=[mu[k]**t*O[k][i] for k in range(len(mu))]
            T+=li**(N-2*t)*sum(v[k]*R[k][l]*v[l] for k,l in product(range(len(mu)),repeat=2))/Z
            assert sum(dot(e,v)**2 for e in E)>=0
            for j,lj in enumerate(lam):
                g_num=sum(O[k][j]*v[k] for k in range(len(mu)))
                if lj<li:
                    B+=li**N/Z*g_num**2/(li*lj)**t
                    npair+=1
        assert B<=(lam[0]/lam[-1])**t*T
        ntrace+=1
print(f'OK: {len(pins)} native source pins; {ncas} exact SU(2) Casimir-cut scalar ratios ({nnegative} negative controls); {ntrace} noncommuting marked-cut trace bounds; {npair} strict pair prices.')
