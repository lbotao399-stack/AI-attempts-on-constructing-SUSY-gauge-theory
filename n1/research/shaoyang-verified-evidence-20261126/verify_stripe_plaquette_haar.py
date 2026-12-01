"""Exact first nonconstant Haar coefficient check: each vertex degree is two."""
from itertools import product
from random import Random

def mul(a,b):
    w,x,y,z=a
    v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)

def con(a):
    return (a[0],-a[1],-a[2],-a[3])

def chain(seq):
    out=(1,0,0,0)
    for q in seq:
        out=mul(out,q)
    return out

G=[tuple((s if i==j else 0) for i in range(4)) for j in range(4) for s in (-1,1)]
Q=[tuple(s*2 if i==j else 0 for i in range(4)) for j in range(4) for s in (-1,1)]+list(product((-1,1),repeat=4))
def case(v,q,mask):
    arrays=[]
    for i,(a,b) in enumerate(zip(v,q)):
        if mask & 1<<i:
            arrays.append([[chain((con(a),x,b,con(y)))[0] for y in G] for x in G])
        else:
            arrays.append([[chain((a,y,con(b),con(x)))[0] for y in G] for x in G])
    n=sum(arrays[0][i][j]*arrays[1][j][k]*arrays[2][k][l]*arrays[3][l][i]
          for i,j,k,l in product(range(8),repeat=4))
    # Each fixed quaternion V,Q represents integer coordinates divided by two.
    # Denominator 4^4 enters both sides. Q8 matches Haar second moments exactly.
    assert 64*n==8**4*chain(v)[0]*chain(q)[0], (n,v,q,mask)
r=Random(173)
count=0
nonzero=0
for _ in range(40):
    v=[r.choice(Q) for _ in range(4)]; q=[r.choice(Q) for _ in range(4)]
    nonzero += bool(chain(v)[0]*chain(q)[0])
    for mask in (0,5,10,15):
        case(v,q,mask)
        count+=1
assert nonzero > 12
print(f'PASS: {count} exact finite Haar contractions, {nonzero}/40 nonzero holonomies, four edge-orientation patterns; no native plaquette expectation evaluated')
