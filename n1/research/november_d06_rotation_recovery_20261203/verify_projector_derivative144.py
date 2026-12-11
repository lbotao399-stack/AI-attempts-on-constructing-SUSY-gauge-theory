"""Exact finite rectangular-projection derivative checks, not Wilson measure data."""
from fractions import Fraction as F
from random import Random
from pathlib import Path
from hashlib import sha1

HERE=Path(__file__).resolve().parent
sources=(HERE, HERE.parent/'r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203',
         HERE.parent/'r144_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203')
def blob(b):
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,sha in {
    "gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "complex_gradient143.md":"7f800f3a6e531b3e7c5bf3d4564c5f501e6cf07f",
}.items():
    f=next((p/name for p in sources if (p/name).is_file()),None)
    assert f is not None and blob(f.read_bytes())==sha, name

def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(a,b):return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def neg(a):return [[-x for x in u] for u in a]
def sub(a,b):return add(a,neg(b))
def prod(*ms):
    z=ms[0]
    for m in ms[1:]:z=mm(z,m)
    return z
def eye(n,s=F(1)):return [[s if i==j else F(0) for j in range(n)] for i in range(n)]
def inv(a):
    n=len(a);r=[list(u)+v for u,v in zip(a,eye(n))]
    for i in range(n):
        j=next(k for k in range(i,n) if r[k][i])
        r[i],r[j]=r[j],r[i]
        x=r[i][i];r[i]=[v/x for v in r[i]]
        for j in range(n):
            if j==i:continue
            x=r[j][i];r[j]=[v-x*u for v,u in zip(r[j],r[i])]
    return [r[i][n:] for i in range(n)]
rng=Random(14404)
def matrix(n,m):
    return [[F(rng.randrange(-3,4),rng.randrange(1,5)) for _ in range(m)] for _ in range(n)]
count=0
for m,n in [(1,2),(2,3),(2,4),(3,5)]:
    for k in range(30):
        b,db=matrix(m,n),matrix(m,n)
        e=F(1,10+k)
        r=inv(add(mm(b,tr(b)),eye(m,e)))
        q=prod(tr(b),r,b)
        p=sub(eye(n),q)
        dr=neg(prod(r,add(mm(db,tr(b)),mm(b,tr(db))),r))
        dq=add(add(prod(tr(db),r,b),prod(tr(b),r,db)),prod(tr(b),dr,b))
        rhs=add(prod(p,tr(db),r,b),prod(tr(b),r,db,p))
        assert dq==rhs
        assert dq==tr(dq)
        # Independently linearize (L+e) R=I.
        assert add(mm(add(mm(db,tr(b)),mm(b,tr(db))),r),
                   mm(add(mm(b,tr(b)),eye(m,e)),dr))==[[F(0)]*m for _ in range(m)]
        count+=1
print("actual source pins: 3; exact rectangular regularized derivative:",count)

# True adjoint gauge-star locality: derivative of each stored link slot changes
# the outgoing site only, in three skew generators. This finite guard is
# in the identity-link frame; generic Ad factors are orthogonal.
basis=[[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]]
sq=lambda y:sum(x*x for x in y)
act=lambda a,x:[sum(v*t for v,t in zip(row,x)) for row in a]
for sites in [2,7,17,29]:
    y=[matrix(4,3) for _ in range(sites)]
    z=matrix(sites,3)
    left=sum(sq(act(a,y[x][j])) for x in range(sites) for j in range(4) for a in basis)
    assert left==2*sum(sq(yy) for site in y for yy in site)
    adj=sum(sq(act(tr(a),z[x])) for x in range(sites) for j in range(4) for a in basis)
    assert adj==8*sum(sq(zz) for zz in z)
print("local derivative incidence checks: 4 synthetic site counts, no V factor")
