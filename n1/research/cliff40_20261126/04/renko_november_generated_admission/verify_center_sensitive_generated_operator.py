"""Exact finite algebra controls, not a physical conditional Haar computation."""
from itertools import product, permutations
from fractions import Fraction as F
from math import prod

def add(x,i,sign=1):
    y=list(x); y[i]+=sign; return tuple(y)
center=0
for n in (4,8,12):
    def adv(x,i):return tuple(z%n for z in add(x,i))
    def V(x,i):return (-1)**x[0] if i==1 else 1
    for x in product(range(n),repeat=4):
        for i in range(4):
            for j in range(i+1,4):
                val=V(x,i)*V(adv(x,i),j)*V(adv(x,j),i)*V(x,j)
                assert val==(-1 if (i,j)==(0,1) else 1)
                center+=1

quat=0
for a,b in product(range(-12,13),range(1,13)):
    t=F(a,b); q0=(1-t*t)/(1+t*t); q3=2*t/(1+t*t)
    assert q0*q0+q3*q3==1
    c=q0*q0-q3*q3; s=2*q0*q3
    # full spin-color HS: SO3 rotation in 12-coordinate space
    H=4*(2*(1-c)**2+2*s*s)
    assert H==32*(1-q0*q0)
    assert H>=16*2*(1-abs(q0))
    quat+=1
seam=0
for L,n in product((3,5,7),(4,8,12)):
    fine=L*n; mid=L//2
    def parent(x):return ((x+mid)//L)%n
    for x in range(fine):
        y=(x+1)%fine
        X,Y=parent(x),parent(y)
        seam_sign=-1 if x==fine-mid-1 else 1
        # theta exponent in units pi/n mod 2n
        a=(Y-X+(n if seam_sign==-1 else 0))%(2*n)
        assert a==(0 if X==Y else 1)
        seam+=1

# actual L=3 centered four-dimensional cell, deterministic tree links I,
# all literal shortest root-to-endpoint paths for the normalized Q row.
sites=list(product((-1,0,1),repeat=4)); site_set=set(sites); root=(0,0,0,0)
tree=set()
for y in sites:
    if y==root:continue
    i=next(i for i in range(4) if y[i])
    step=-y[i]; z=add(y,i,step)
    tree.add((y if step>0 else z,i))
assert len(tree)==len(sites)-1
edges=[(x,i) for x in sites for i in range(4) if add(x,i) in site_set]
rots=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
def sqnorm(x):return sum(t*t for t in x)
def vs(x,y):return tuple(a-b for a,b in zip(x,y))
def spinrot(R,v):return tuple(R[j%3]*z for j,z in enumerate(v))
cell=0
for seed in range(24):
    U={e:rots[0] if e in tree else rots[(seed+idx)%4] for idx,e in enumerate(edges)}
    u={x:tuple(F((7*j+sum((i+1)*v for i,v in enumerate(x))+seed)%11-5,7) for j in range(12)) for x in sites}
    v=tuple(F((j+2*seed)%9-4,3) for j in range(12))
    E=sum(sqnorm(vs(u[x],spinrot(U[x,i],u[add(x,i)]))) for x,i in edges)
    Qu=[F(0)]*12
    for y in sites:
        axes=[i for i in range(4) if y[i]]
        orders=list(permutations(axes))
        for order in orders:
            x=root; R=(1,1,1)
            for i in order:
                z=add(x,i,y[i]); e=(x if y[i]>0 else z,i)
                R=tuple(a*b for a,b in zip(R,U[e])); x=z
            assert x==y
            w=spinrot(R,u[y])
            assert sqnorm(vs(w,u[root]))<=len(order)*E
            for j,z in enumerate(w):Qu[j]+=z/F(9*len(orders))
    A=sqnorm(vs(v,Qu))
    w=tuple(z/9 for z in v)
    assert sum(sqnorm(vs(u[y],w)) for y in sites)<=2*A+8*81*4*E
    assert 48*A+(3+192*81*4)*E<=(6+384*81*4)*(A+E/2)
    cell+=1
print(f"PASS {center} center-flux faces + {quat} exact quaternion HS + {seam} AP phase controls + {cell} all-shortest-path cell energy controls")
