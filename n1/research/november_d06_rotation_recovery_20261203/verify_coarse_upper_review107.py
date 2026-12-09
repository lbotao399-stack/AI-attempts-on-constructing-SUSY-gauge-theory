"""Pure standard library. Exact non-Abelian seam/filling and finite bathtub/MLR sanity.
No simulation of Wilson--Majorana fields and no proof of a Haar asymptotic."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

def edges(seq, x, n):
    x=tuple(x); out=[]
    for d in seq:
        j=abs(d)-1
        z=list(x);z[j]=(z[j]+(1 if d>0 else -1))%n;z=tuple(z)
        out.append((x if d>0 else z,j,1 if d>0 else -1))
        x=z
    return out

def inv(w):return [(x,j,-s) for x,j,s in reversed(w)]
def reduced(w):
    a=[]
    for x,j,s in w:
        if a and a[-1]==(x,j,-s):a.pop()
        else:a.append((x,j,s))
    return a

def nine(x,n,a,b):
    u=[a]*3+[b]*3; v=[b]*3+[a]*3
    start=edges(u,x,n)
    filled=[]; k=0
    while u!=v:
        i=next(i for i in range(5) if u[i]==a and u[i+1]==b)
        w=edges(u,x,n)
        u[i],u[i+1]=u[i+1],u[i]
        w1=edges(u,x,n)
        pre=w[:i]
        perimeter=w[i:i+2]+inv(w1[i:i+2])
        assert len(set((p,j)for p,j,_ in perimeter))==4
        filled += pre+perimeter+inv(pre)
        k+=1
    assert k==9
    assert reduced(filled)==reduced(start+inv(edges(v,x,n)))
    return k

ng=0
for n in (6,9,12):
    for x in product(range(0,n,3),repeat=4):
        for a,b in permutations(range(1,5),2):
            nine(x,n,a,b); ng+=1
s=F(1,512)
assert (9+4*36)*s+F(1,2)==F(409,512)<1
assert 1-18*s/8>F(1,2)
assert F(1,2)*F(1,2)*F(1,8)**2==F(1,256)
assert s*s/2==F(1,524288)

# Binary tetrahedral group, Re(m^-1 v) equal to its Euclidean dot product.
pts=[tuple(F(z if i==j else 0) for i in range(4)) for j in range(4) for z in (-1,1)]
pts += list(product((F(-1,2),F(1,2)),repeat=4))
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
d=[[int(2*dot(x,y))for y in pts] for x in pts]
assert set(t for r in d for t in r)==set(range(-2,3))
q=lambda k,t:F(2)**(k*t)
kmax=5; count=0
for m in range(24):
    for thr in range(-2,3):
        last=F(0)
        for k in range(kmax+1):
            w=[q(k,t) for t in d[m]]
            z=sum(w)
            best=sum(a for a,t in zip(w,d[m]) if t>=thr)/z
            assert last<=best;last=best
            for W in range(24):
                now=sum(a for a,t in zip(w,d[W]) if t>=thr)/z
                assert now<=best
                count+=1
print(f"PASS {ng} ordinary noncommuting 3x3 square identities on periodic grids, including seam and all ordered orientations; 4 rational guard and exponent checks; {count} exact tilted-Haar cap comparisons on the 24-element quaternion subgroup.")
