"""Exact rational ordered path/connector check; not an optimization solver."""
from fractions import Fraction as F
from itertools import permutations,product
from random import Random
rng=Random(553)
idq=(F(1),F(0),F(0),F(0))
qs=[idq,(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(8,17),F(0),F(0),F(15,17))]
def mul(p,q):
    a,b,c,d=p; x,y,z,w=q
    return (a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(k,x):return tuple(k*a for a in x)
def e(i):return tuple(int(j==i) for j in range(4))
def link(x,i):
    return qs[(sum((j+3)*a*a+7*a for j,a in enumerate(x))+5*i)%len(qs)]
def fr(x,a):
    return qs[(sum((i+2)*v*v+7*v for i,v in enumerate(x))+3*sum((i+1)*v for i,v in enumerate(a)))%len(qs)] if any(a) else idq
def path(U,x,w):
    q=idq
    for i,s in w:
        if s==1:q=mul(q,U(x,i));x=add(x,e(i))
        else:x=add(x,scale(-1,e(i)));q=mul(q,inv(U(x,i)))
    return q
rots=[]
for pi in permutations(range(4)):
    par=(-1)**sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))
    for ss in product((-1,1),repeat=4):
        if par*ss[0]*ss[1]*ss[2]*ss[3]==1:rots.append((pi,ss))
assert len(rots)==192
n=0
for pi,ss in rots:
    def R(x):return tuple(ss[pi.index(j)]*x[pi.index(j)] for j in range(4))
    def Ri(x):return tuple(ss[i]*x[pi[i]] for i in range(4))
    def Ur(y,j):
        i=pi.index(j)
        return link(Ri(y),i) if ss[i]==1 else inv(link(Ri(add(y,e(j))),i))
    def frR(y,a):return fr(Ri(y),Ri(a))
    # exact signed arbitrary path transformation
    x=tuple(rng.randrange(-3,4) for _ in range(4))
    w=[(rng.randrange(4),rng.choice((-1,1))) for _ in range(6)]
    assert path(Ur,R(x),[(pi[i],s*ss[i]) for i,s in w])==path(link,x,w)
    n+=1
    # actual soft connector on negative mapped bond uses positive at shifted base.
    L=3
    for i in range(4):
        j=pi[i]
        for a in [(0,0,0,0),(1,-1,0,1),(-1,0,1,-1)]:
            old=mul(mul(fr(x,a),path(link,add(scale(L,x),a),[(i,1)]*L)),inv(fr(add(x,e(i)),a)))
            y=R(x) if ss[i]==1 else add(R(x),scale(-1,e(j)))
            new=mul(mul(frR(y,R(a)),path(Ur,add(scale(L,y),R(a)),[(j,1)]*L)),inv(frR(add(y,e(j)),R(a))))
            assert new==(old if ss[i]==1 else inv(old))
            n+=1
    # doubled odd-root embedding translation.
    one=(1,1,1,1)
    def rootR(z):return add(one,R(add(z,scale(-1,one))))
    def rootRi(z):return add(one,Ri(add(z,scale(-1,one))))
    def Uf(y,j):
        i=pi.index(j)
        return link(rootRi(y),i) if ss[i]==1 else inv(link(rootRi(add(y,e(j))),i))
    for i in range(4):
        j=pi[i]
        oldroot=add(scale(2,x),one)
        assert rootR(oldroot)==add(scale(2,R(x)),one)
        old=path(link,oldroot,[(i,1)]*2)
        y=R(x) if ss[i]==1 else add(R(x),scale(-1,e(j)))
        new=path(Uf,add(scale(2,y),one),[(j,1)]*2)
        assert new==(old if ss[i]==1 else inv(old))
        n+=1
print(f"PASS {n} exact rational signed path, soft connector, and hard2 identities")
