"""Exact complete pair Q2 diagnostics on finite lifted patches."""
import itertools,random
from fractions import Fraction as F
rng=random.Random(2240)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def scale(s,a):return tuple(s*x for x in a)
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def bracket(a,b):return scale(-2,cross(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
zero=(0,0,0);one=(1,0,0,0);qzero=(0,0,0,0)
def vsum(vs):return tuple(map(sum,zip(*vs)))
def mean(vs):return scale(F(1,len(vs)),vsum(vs))
def mul(a,b):
    v,w=a[1:],b[1:]
    return (a[0]*b[0]-dot(v,w),*sub(add(scale(a[0],w),scale(b[0],v)),cross(v,w)))
def exp2(a,b):return one,(0,*a),(-dot(a,a)*F(1,2),*b)
def qprod(x,y):
    return tuple(vsum(mul(x[k],y[j-k]) for k in range(j+1)) for j in range(3))
# all 24 orders even when a displacement is zero, exactly like native pair objective
orders=list(itertools.permutations(range(4)))
P=list(itertools.product((-1,0),repeat=4));root=(0,0,0,0)
for trial in range(3):
    fields={}
    def read(x,i):
        key=(x,i)
        if key not in fields:fields[key]=(tuple(rng.randrange(-3,4) for k in range(3)),tuple(rng.randrange(-2,3) for k in range(3)))
        return fields[key]
    def path(x,y,o):
        pos=list(x);p=q=zero
        for i in o:
            d=y[i]-pos[i]
            for k in range(abs(d)):
                if d<0:pos[i]-=1
                a,b=read(tuple(pos),i)
                if d<0:a,b=neg(a),neg(b)
                q=add(q,add(b,scale(F(1,2),bracket(p,a))))
                p=add(p,a)
                if d>0:pos[i]+=1
        assert tuple(pos)==y
        return p,q
    def patch(r):
        S=[add(r,x) for x in P]
        pairs={(x,y,o):path(x,y,o) for x in S for y in S for o in orders}
        for (x,y,o),(p,q) in pairs.items():
            assert pairs[y,x,o[::-1]]==(neg(p),neg(q))
        u={x:neg(mean([pairs[x,y,o][0] for y in S for o in orders])) for x in S}
        assert vsum(u.values())==zero
        v={x:neg(mean([sub(q,scale(F(1,2),bracket(p,u[y]))) for y in S for o in orders for p,q in [pairs[x,y,o]]])) for x in S}
        assert vsum(v.values())==zero
        for x in S:
            rr1=[];rr2=[]
            for y in S:
                for o in orders:
                    p,q=pairs[x,y,o]
                    rr1.append(sub(add(u[x],p),u[y]))
                    rr2.append(add(sub(add(v[x],q),v[y]),scale(F(1,2),sub(sub(bracket(u[x],p),bracket(u[x],u[y])),bracket(p,u[y])))))
            assert vsum(rr1)==zero and vsum(rr2)==zero
        ur={x:sub(u[x],u[r]) for x in S}
        vr={x:sub(sub(v[x],v[r]),scale(F(1,2),bracket(u[r],u[x]))) for x in S}
        assert ur[r]==zero and vr[r]==zero
        for x in S:assert qprod(exp2(neg(u[r]),neg(v[r])),exp2(u[x],v[x]))==exp2(ur[x],vr[x])
        return ur,vr
    R=(3,0,0,0);uL,vL=patch(root);uR,vR=patch(R)
    ell1=[];ell2=[];raw=[]
    for x in P:
        y=add(x,R)
        p,q=path(x,y,orders[0])
        u,v,w,z=uL[x],vL[x],uR[y],vR[y]
        a=sub(add(u,p),w)
        b=add(sub(add(v,q),z),scale(F(1,2),sub(sub(bracket(u,p),bracket(u,w)),bracket(p,w))))
        rawterm=qprod(qprod(exp2(u,v),exp2(p,q)),exp2(neg(w),neg(z)))
        assert rawterm==exp2(a,b)
        ell1.append(a);ell2.append(b);raw.append(rawterm)
    m1=mean(ell1);m2=mean(ell2);avg=tuple(mean([z[k] for z in raw]) for k in range(3))
    var=mean([(dot(x,x),) for x in ell1])[0]-dot(m1,m1)
    assert var>=0
    # actual positive inverse quaternion norm through degree2 multiplies 1+t² Var/2
    normalized=qprod(avg,(one,qzero,(var/2,0,0,0)))
    assert normalized==exp2(m1,m2)
print('PASS 3 exact mixed-color complete 24-order patch pairs, physical root jets, connector quaternion-normalization Q2')
