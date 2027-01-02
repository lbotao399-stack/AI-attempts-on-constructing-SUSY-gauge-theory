"""Finite structural check: preserve numbered powers, spin/region tags,
one grouped raw path and one fixed master weight. Exact integer prices."""
from random import Random
r = Random(432)
def transform(x, perm):
    tag,*ys=x
    if tag=='leaf': return (tag,perm[ys[0]])
    if tag=='free': return x
    if tag=='sum': return (tag,ys[0],transform(ys[1],perm))
    if tag=='pair': return (tag,ys[0],transform(ys[1],perm),transform(ys[2],perm))
    if tag=='series': return (tag,ys[0],transform(ys[1],perm))
    if tag=='signed': return (tag,ys[0],ys[1],ys[2],transform(ys[3],perm))
    raise AssertionError(x)
def randpath(d):
    if not d: return ('leaf',r.randrange(7)) if r.randrange(2) else ('free',r.randrange(7))
    t=r.randrange(4)
    if t==0:return ('sum',r.randrange(2),randpath(d-1))
    if t==1:return ('pair',r.randrange(11),randpath(d-1),randpath(d-1))
    if t==2:return ('series',r.randrange(9),randpath(d-1))
    return ('signed',r.randrange(384),r.randrange(2),r.randrange(4),randpath(d-1))
def price(x):
    if x[0] in ('leaf','free'):return 1+x[1]
    if x[0]=='pair':return price(x[-2])*price(x[-1])
    return price(x[-1])
for _ in range(1000):
    p=randpath(5)
    a=list(range(7));b=list(range(7))
    r.shuffle(a);r.shuffle(b)
    inv=[b.index(i) for i in range(7)]
    p0=transform(p,a);pz=transform(p0,b)
    assert pz==transform(p,[b[a[i]] for i in range(7)])
    # one retained free or raw-end label, not a pair with a flat label
    sharp=('sum',r.randrange(2),p0)
    actual=transform(sharp,b)
    assert transform(actual,inv)==sharp
    weight=r.randrange(1,100)
    assert price(transform(actual,inv))*weight==price(sharp)*weight
print('PASS: 1000 finite numbered path/shape/price cases; not native compiler replay')
