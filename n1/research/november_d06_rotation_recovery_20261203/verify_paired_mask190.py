"""Finite exact checks of geometry, quaternion algebra and nesting.
Does not test an interacting Wilson spectral gap or a continuum limit.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

def step(x,i,n):
    return tuple((v+(k==i)) % n for k,v in enumerate(x))

faces=0
active_two=0
for n in (6,12):
    pairs={}
    for x in product(range(0,n,6),repeat=4):
        pairs[(x,0)]=x
        pairs[(step(x,1,n),0)]=x
    pair_faces={i:0 for i in pairs.values()}
    for x in product(range(n),repeat=4):
        for i in range(4):
            for j in range(i+1,4):
                labels=[(x,i),(step(x,i,n),j),(step(x,j,n),i),(x,j)]
                z=[pairs[e] for e in labels if e in pairs]
                assert len(z)<=2
                if len(z)==2:
                    assert z[0]==z[1]
                    pair_faces[z[0]]+=1
                    active_two+=1
                faces+=1
    assert all(k==1 for k in pair_faces.values())
    assert len(pairs)==2*(n//6)**4

def mul(u,v):
    a,b,c,d=u; e,f,g,h=v
    return (a*e-b*f-c*g-d*h,
            a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,
            a*h+b*g-c*f+d*e)
def conj(u):
    return (u[0],-u[1],-u[2],-u[3])
def orient(u,sign):
    return conj(u) if sign else u
def add(u,v):
    return tuple(a+b for a,b in zip(u,v))
units=[tuple(F(s)*(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
units += [tuple(F(s,2) for s in v) for v in product((-1,1),repeat=4)]
rng=Random(190)
qchecks=0
for _ in range(1200):
    u,v,s,t=rng.choices(units,k=4)
    A,B=rng.choices(units[2:8],k=2)
    du,dv=mul(A,u),mul(B,v)
    assert sum(x*y for x,y in zip(u,du))==0
    assert sum(x*y for x,y in zip(v,dv))==0
    for si,sj in product((False,True),repeat=2):
        def b(x,y):
            return mul(mul(mul(orient(x,si),s),orient(y,sj)),t)[0]
        z=b(add(u,du),add(v,dv))-b(add(u,du),v)-b(u,add(v,dv))+b(u,v)
        assert z==b(du,dv)
        assert z*z<=sum(x*x for x in du)*sum(y*y for y in dv)==1
        qchecks+=1

# Nonproduct finite probabilities and exact nesting for every subset of a pair.
states=list(product((-1,1),repeat=3))
w={x:F((5 if x[0]==x[1] else 2)*(3 if x[1]==x[2] else 1)) for x in states}
def proj(active,f):
    out={}
    for x in states:
        yy=[z for z in states if all(z[j]==x[j] for j in range(3) if j not in active)]
        out[x]=sum(w[z]*f[z] for z in yy)/sum(w[z] for z in yy)
    return out
checks=0
nonzero=0
for _ in range(31):
    f={x:F(rng.randrange(-10,11),rng.randrange(1,7)) for x in states}
    for s in ((0,1),(1,2),(2,0)):
        for t in ((s[0],),(s[1],),s):
            ft=proj(t,f)
            j={x:f[x]-ft[x] for x in states}
            assert all(v==0 for v in proj(s,j).values())
            nonzero+=any(v for v in j.values())
            checks+=1
assert nonzero
# In this nonproduct exact fixture the observed bit chooses which of two
# entire pairs is weak. Both the global and local held schemes know that bit.
st5=list(product((-1,1),repeat=5))
w5={x:F(2+sum(x[k]==x[k+1] for k in range(4))+2*(x[0]==x[-1])) for x in st5}
def adapt_proj(key,f):
    out={}
    for x in st5:
        yy=[z for z in st5 if key(z)==key(x)]
        out[x]=sum(w5[z]*f[z] for z in yy)/sum(w5[z] for z in yy)
    return out
def strong(x):
    return {0,1} if x[-1]==-1 else {2,3}
def obs_for(x,edit):
    return tuple((i,x[i]) for i in range(5) if i not in edit)
ntrim=0
for _ in range(24):
    f={x:F(rng.randrange(-10,11),rng.randrange(1,7)) for x in st5}
    trim=lambda x:obs_for(x,strong(x))
    for local in ({0,1},{2,3},{0,1,2,3}):
        loc=lambda x:obs_for(x,strong(x)&local)
        fl=adapt_proj(loc,f)
        assert all(v==0 for v in adapt_proj(trim,{x:f[x]-fl[x] for x in st5}).values())
        ntrim+=1
    for color in ({0,2},{1,3}):
        part=lambda x:obs_for(x,strong(x)&color)
        fc=adapt_proj(lambda x:obs_for(x,color),f)
        assert adapt_proj(part,fc)==fc
        ntrim+=1

assert 4-F(15,16)*(3-F(1,4))*4==-F(101,16)
assert -F(101,16)+4+F(1,5)==-F(169,80)
assert 2-F(101,32)+F(1,5)==-F(153,160)
print(f"{faces} periodic face checks, {active_two} unique actual shared faces, "
      f"{qchecks} exact quaternion mixed-block/metric guards, {checks} positive nonproduct nesting checks, "
      f"{ntrim} adaptive held-projection checks, and three exact rarity/price exponents")
