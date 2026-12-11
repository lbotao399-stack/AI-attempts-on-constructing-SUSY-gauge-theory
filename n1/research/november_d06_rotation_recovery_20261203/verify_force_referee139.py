"""Independent referee R139: constructive one-flip Haar witnesses, ordered SU2 jets."""
from fractions import Fraction as F
from itertools import product, combinations

def mv(x,i,s,n):
    return tuple((v+(s if k==i else 0))%n for k,v in enumerate(x))
def leaf(x,path,n):
    out=[]
    for d in path:
        i=abs(d)-1; y=mv(x,i,1 if d>0 else -1,n)
        out.append(((x if d>0 else y,i),d>0)); x=y
    return out
def leaves(x,i,j,n):
    u=i+1; v=j+1; seq=[u,v,-u,-v]
    return [leaf(x,seq[k:]+seq[:k],n) for k in range(4)]
def support(L):return {e for e,t in L}
origin=(0,0,0)
for n in (4,5,6):
    edges=[(x,i) for x in product(range(n),repeat=3) for i in range(3)]
    stars={e:set() for e in edges}
    for x in product(range(n),repeat=3):
        for i,j in combinations(range(3),2):
            face=support(leaves(x,i,j,n)[0])
            for e in face:stars[e]|=face
    ps=leaves(origin,0,1,n)
    target=support(ps[0])^support(ps[2])
    # Construct one explicit sign z for each potential Haar location e:
    # choose a target edge not belonging even to the union of the four faces.
    margin=min(len(target-stars[e]) for e in edges)
    assert margin>=1
    print('N',n,':',len(edges),'single-minus-edge witnesses, min private target edges',margin)

n=5
zero=(F(0),)*4; one=(F(1),*zero[1:])
def add(*qs):return tuple(map(sum,zip(*qs)))
def scale(x,q):return tuple(x*t for t in q)
def mul(p,q):
    a,x,y,z=p; b,u,v,w=q
    return a*b-x*u-y*v-z*w,a*u+x*b-y*w+z*v,a*v+y*b-z*u+x*w,a*w+z*b-x*v+y*u
def inv(q):return (q[0],*[-t for t in q[1:]])
pool=[tuple(F(v,b) for v in q) for b,q in
      [(5,(3,4,0,0)),(5,(0,0,3,4)),(13,(5,0,12,0)),(25,(7,24,0,0)),(7,(2,3,6,0))]]
def val(e):
    (x,y,z),i=e
    return pool[(x+3*y+2*z+3*i)%len(pool)]
def jet(L,i,a,signs):
    out=(origin,i); inc=(mv(origin,i,-1,n),i)
    T=tuple(-F(1,2) if k==a+1 else F(0) for k in range(4))
    C=(one,zero,zero)
    for e,forward in L:
        u=scale(signs.get(e,1),val(e))
        p=(u, (mul(T,u) if e==out else mul(u,T)) if e in (out,inc) else zero,
           scale(-F(1,4),u) if e in (out,inc) else zero)
        if not forward:p=tuple(map(inv,p))
        U,D,H=C; v,d,h=p
        C=mul(U,v),add(mul(D,v),mul(U,d)),add(mul(H,v),scale(2,mul(D,d)),mul(U,h))
    return C
cs=leaves(origin,0,1,n)
private=[next(iter(support(cs[k])-set().union(*(support(cs[l]) for l in range(4) if l!=k)))) for k in range(4)]
assert len(set(private))==4
beta=F(29,11)
w=F(0)
for s in product((-1,1),repeat=4):
    signs=dict(zip(private,s)); qs=[jet(L,0,0,signs)[0] for L in cs]
    # source electric plus-generator Hessian directly on ordered holonomies.
    h=sum(jet(L,i,a,signs)[2][0] for L in cs for i in range(3) for a in range(3))
    assert -h/8==F(3,16)*sum(q[0] for q in qs)
    Fcomp=tuple(-F(1,2)*sum(q[k] for q in qs) for k in (1,2,3))
    w+=s[0]*s[2]*(-beta*sum(t*t for t in Fcomp)/8-h/8)/16
p,q=[jet(cs[k],0,0,{})[0] for k in (0,2)]
expected=-beta/16*sum(x*y for x,y in zip(p[1:],q[1:]))
assert expected==w and w!=0 and mul(p,q)!=mul(q,p)
print('noncommuting fundamental loops; exact Hessian and eight-character coefficient',w)
