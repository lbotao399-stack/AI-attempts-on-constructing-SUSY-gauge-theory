"""R135 finite exact checks: periodic leafless replica geometry, rational
posterior/rare-event guards, and Haar polynomial cycle moment diagnostic.
Not a numerical proof of the actual Gaussian channel analytic estimate.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import Counter
from random import Random

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
    'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
    'sparse_orbit_localization.md':('d06_r86','b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a'),
    'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
    'center_quotient_covariant_transport.md':('d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
    'observation134.md':('r134_research','85075931978ed840c8ded1a6905d6971b9dc17e0'),
    'collective134.md':('r134_research','97ad7d945335f44be0571344c4142ff9559f9e96'),
    'clip_entropy134.md':('r134_research','910b34a068585baa255d1135b4571d86ac7204f4'),
}
for name,(folder,pin) in pins.items():
    cand=(here/name,here.parent/folder/name,here.parent/'r134_leads/replay_repo'/scope/name)
    valid=[]
    for p in cand:
        if p.is_file():
            b=p.read_bytes(); valid.append(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
    assert pin in valid,(name,pin,valid)

# actual nearest-neighbor fundamental roster, not a multigraph
N=6
z=(0,0,0,0)
def sh(x,i,k=1): return tuple((x[j]+(k if i==j else 0))%N for j in range(4))
def plaq(x,i,j): return {(x,i),(sh(x,i),j),(sh(x,j),i),(x,j)}
def end(e): x,i=e; return x,sh(x,i)
def leafless(A):
    degree=Counter(y for e in A for y in end(e))
    return all(v>=2 for v in degree.values())
def components(A):
    rem=set(A);out=[]
    while rem:
        e=rem.pop();K={e};V=set(end(e))
        while True:
            zeta={f for f in rem if V.intersection(end(f))}
            if not zeta: break
            rem-=zeta;K|=zeta;V|={y for f in zeta for y in end(f)}
        out.append(K)
    return out
p=plaq(z,0,1)
# same-corner transverse, shared edge, disjoint, periodic wrap, with leaf
rosters=[p,p|plaq(z,2,3),p|plaq(z,0,2),p|plaq(sh(z,3,2),0,1),
         plaq((N-1,0,0,0),0,1)|plaq((N-1,1,0,0),0,1),
         p|{(sh(z,0),3)},p|plaq(sh(z,1),0,1)|{(sh(z,3),0)}]
counts=Counter(); t=Q(1,100); rt=Q(1,10)
for S in rosters:
    E=sorted(S); M=[]
    for bits in range(1,1<<len(E)):
        A={e for i,e in enumerate(E) if (bits>>i)&1}
        if leafless(A):
            assert all(len(B)>=4 for B in components(A));M.append(A)
            counts['leafless subsets']+=1
    total=Q(0)
    for rep in product(M,repeat=4):
        k=Counter(e for A in rep for e in A)
        if 1 in k.values():
            counts['singleton output cancellations']+=1;continue
        C=components(k); assert all(len(B)>=4 for B in C)
        assert all(2<=c<=4 for c in k.values())
        inc=sum(k.values());assert inc>=16 and inc>=2*len(k)
        if len(C)==1:
            counts['single components']+=1; assert rt**inc<=t**max(8,len(k))
        else:
            counts['multiple components']+=1; assert rt**inc<=t**(4*len(C))
        total+=rt**inc
    # crude fixed fixture bound suffices to check t-power (not asymptotic count).
    assert total<=len(M)**4*t**8

# 24-point rational spherical Haar cubature exact through degree four.
axis=[tuple(Q(sign if i==j else 0) for i in range(4)) for j in range(4) for sign in (-1,1)]
cube=[tuple(Q(k,2) for k in signs) for signs in product((-1,1),repeat=4)]
cub=axis+cube
assert all(sum(v[i]*v[j] for v in cub)/24==Q(i==j,4) for i in range(4) for j in range(4))
for a,b,c,d in product(range(4),repeat=4):
    rhs=Q((a==b)*(c==d)+(a==c)*(b==d)+(a==d)*(b==c),24)
    assert sum(v[a]*v[b]*v[c]*v[d] for v in cub)/24==rhs
    counts['Haar fourth tensor']+=1
# A simple cycle linear-centered output diagnostic: true Haar second moment
# along vertices gives tr(L_{theta1} ... L_{theta4})/4^4. For flat hidden U,
# the product trace is 4 times the scalar quaternion product. The final
# independent direction's fourth moment is 1/8 for every unit prefix.
def mul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def real(a,b): return mul(a,b)[0]
rng=Random(135)
for _ in range(128):
    a=(Q(1),Q(0),Q(0),Q(0))
    for _ in range(3): a=mul(a,rng.choice(cub))
    assert sum(x*x for x in a)==1
    assert sum(real(a,b)**4 for b in cub)/24==Q(1,8)
    assert sum(real(a,b)**2 for b in cub)/24==Q(1,4)
    assert sum(real(a,b) for b in cub)/24==0
    counts['cycle moment prefixes']+=1
# Independent disjoint cycles, c_i with zero odd moments and given second,
# fourth moments. Exact fourth moment expands (c1+c2+c1*c2)^4.
from math import factorial
mu={0:Q(1),1:Q(0),2:t**4/Q(4**7),3:Q(0),4:t**8/Q(8*4**12)}
M4=Q(0)
for i in range(5):
    for j in range(5-i):
        k=4-i-j;M4+=Q(factorial(4),factorial(i)*factorial(j)*factorial(k))*mu[i+k]*mu[j+k]
assert M4>=2*mu[4]+6*mu[2]**2 and M4<=Q(1,10)*t**8

# Actual rational finite likelihood/posterior calculations.  The analytic
# entropy log inequality is not evaluated by floating approximations here.
for _ in range(256):
    hidden=[rng.randrange(1,20) for i in range(5)]; hidden=[Q(c,sum(hidden)) for c in hidden]
    lam=[rng.randrange(1,20) for j in range(6)]; lam=[Q(c,sum(lam)) for c in lam]
    cond=[]
    for i in range(5):
        h=[rng.randrange(1,20) for j in range(6)];cond.append([Q(c,sum(h)) for c in h])
    L=[[cond[i][j]/lam[j] for j in range(6)] for i in range(5)]
    mark=[Q(rng.randrange(-20,21),20) for i in range(5)];M=max(abs(x) for x in mark)
    qm=sum(hidden[i]*mark[i] for i in range(5))
    for j in range(6):
        rr=sum(hidden[i]*L[i][j] for i in range(5))
        X=sum(hidden[i]*(L[i][j]-1)**2 for i in range(5))
        DD=sum(hidden[i]*L[i][j]*(mark[i]-qm) for i in range(5))/rr
        assert (rr-1)**2<=X
        assert (rr*DD)**2<=4*M*M*X
        # synthetic rational scalar envelopes on the actual r and second moment
        s2=sum(hidden[i]*L[i][j]**2 for i in range(5))
        A=s2-rr-Q(rng.randrange(10),17);B=rr-1+Q(rng.randrange(10),23)
        assert A-B<=X
        for c in (Q(1,100),Q(1,10),Q(1,2)):
            if X>c: assert X<=X*X/c
        counts['posterior envelope']+=1
print('PASS',len(pins),'authentic source pins;',dict(counts),'; actual cofinal periodic rosters; exact disjoint-cycle fourth polynomial')
