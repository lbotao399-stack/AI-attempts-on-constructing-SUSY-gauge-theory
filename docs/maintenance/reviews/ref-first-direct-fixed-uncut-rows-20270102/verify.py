"""Exact first hard+soft physical predictor degree-two/force diagnostics."""
from fractions import Fraction as F
import itertools,random
rng=random.Random(5512)
zero=(0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return scale(-1,a)
def scale(c,a):return tuple(c*v for v in a)
def bracket(a,b):return scale(-2,(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]))
def mean(vs):return scale(F(1,len(vs)),tuple(map(sum,zip(*vs))))
def prod(j,k):
    return add(j[0],k[0]),add(add(j[1],k[1]),scale(F(1,2),bracket(j[0],k[0])))
def inv(j):return scale(-1,j[0]),scale(-1,j[1])
orders=list(itertools.permutations(range(4)))
P=[(i,j,0,0) for i,j in itertools.product((0,1),repeat=2)]
root=(0,0,0,0);right=(3,0,0,0);B=(F(2,3),F(-3,5),F(7,4))
for rep in range(12):
    raw={}
    def get(x,i):
        if (x,i) not in raw:raw[x,i]=(tuple(rng.randrange(-3,4) for k in range(3)),tuple(rng.randrange(-2,3) for k in range(3)))
        return raw[x,i]
    def children(x,i,s):
        y=tuple(2*v+1 for v in x);z=tuple(v+(j==i) for j,v in enumerate(y))
        return [add(a,scale(s,d)) for a,d in (get(y,i),get(z,i))]
    def mid(x,i,s,mode):
        a,b=children(x,i,s);q=scale(F(1,2),bracket(a,b))
        if mode=='total':return add(a,b),q
        if mode=='intrinsic':return add(a,b),zero
        if mode=='carry':return q,zero
        raise ValueError
    def path(x,y,o,s,mode):
        pos=list(x);z=(zero,zero)
        for i in o:
            d=y[i]-pos[i]
            for _ in range(abs(d)):
                if d<0:pos[i]-=1
                if mode=='fine':
                    child=[(v,zero) for v in children(tuple(pos),i,s)]
                    if d<0:child=[inv(k) for k in child[::-1]]
                    for k in child:z=prod(z,k)
                else:
                    k=mid(tuple(pos),i,s,mode)
                    z=prod(z,inv(k) if d<0 else k)
                if d>0:pos[i]+=1
        return z
    def patch(r,s,mode):
        S=[add(x,r) for x in P]
        p={(x,y,o):path(x,y,o,s,mode) for x in S for y in S for o in orders}
        u={x:scale(-1,mean([p[x,y,o][0] for y in S for o in orders])) for x in S}
        v={x:scale(-1,mean([sub(q,scale(F(1,2),bracket(a,u[y]))) for y in S for o in orders for a,q in [p[x,y,o]]])) for x in S}
        return {x:prod(inv((u[r],v[r])),(u[x],v[x])) for x in S}
    def pred(s,mode):
        L,R=patch(root,s,mode),patch(right,s,mode)
        J=[prod(prod(L[x],path(x,add(x,right),orders[0],s,mode)),inv(R[add(x,right)])) for x in P]
        return mean([x[0] for x in J]),mean([x[1] for x in J])
    rows={}
    for s in (-2,-1,0,1,2):
        q1,q2=pred(s,'total')
        # direct composite vs completely expanded signed physical fine links
        assert (q1,q2)==pred(s,'fine')
        i1,i2=pred(s,'intrinsic');c1,c2=pred(s,'carry')
        assert q1==i1 and q2==add(i2,c1)
        rows[s]=sub(scale(-1,q2),scale(F(1,2),bracket(B,q1)))
    # exact third differences vanish; derivative central polarization
    assert add(sub(add(rows[2],scale(3,rows[0])),scale(3,rows[1])),neg(rows[-1]))==zero
    assert add(sub(add(rows[1],scale(3,rows[-1])),scale(3,rows[0])),neg(rows[-2]))==zero
    d=scale(F(1,2),sub(rows[1],rows[-1]));d2=scale(F(1,4),sub(rows[2],rows[-2]))
    assert d==d2
print('PASS 12 exact hard-expanded/soft physical predictor and homogeneous row force polarization diagnostics')
