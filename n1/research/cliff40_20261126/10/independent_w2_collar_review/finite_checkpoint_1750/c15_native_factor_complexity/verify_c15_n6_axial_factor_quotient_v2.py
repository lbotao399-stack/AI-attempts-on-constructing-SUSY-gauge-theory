from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial,gcd,prod
N=43;R=21;T=N**4*24
X=tuple(product(range(-4,5),repeat=4))
ROLL=(1,4,10,16,19,16,10,4,1)
WT=tuple(prod(ROLL[x+4] for x in xs) for xs in X)
W0=81**4
assert sum(WT)==W0
CENTERS=tuple(product((0,3),repeat=4))
Ds=tuple(tuple((a-b)%6 for a,b in zip((0,1,0,0),c)) for c in CENTERS)
def phase(t,d):return (t-d+5)//6
def cb(v,a):return v^(1<<(3-a))

@lru_cache(None)
def classes(d):
    out=Counter();null=(0,)*len(X)
    for mask in product((0,1),repeat=3):
        bef=tuple(i+1 for i,m in enumerate(mask) if m)
        aft=tuple(i for i in (1,2,3) if i not in bef)
        ap=prod(sum(r%6==d[i] for r in range(-R,R+1)) for i in aft)
        mul=factorial(len(bef))*factorial(len(aft))*N**len(bef)
        out[null]+=N*mul*(N**len(aft)-ap)
        gate=tuple(all(x[i]%6==d[i] for i in bef) for x in X)
        fx=tuple(phase(x[0],d[0]) for x in X)
        home=all(d[i]==0 for i in bef)
        for r0 in range(-R,R+1):
            s=phase(r0,d[0])
            h=(phase(0,d[0])-s)*home
            out[tuple((a-s)*g-h for a,g in zip(fx,gate))]+=mul*ap
    o=tuple(sorted((s,w) for s,w in out.items() if w))
    assert len(o)==58 and sum(w for s,w in o)==T
    return o

def cmul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def power(k):
    a=(3,4 if k>=0 else -4); b=(1,0)
    for i in range(abs(k)):b=cmul(a,b)
    scale=5**(24-abs(k))
    return b[0]*scale,b[1]*scale
POW=tuple(power(k) for k in range(-24,25))
def ray(x,y):
    g=gcd(x,y)
    return x//g,y//g
def projected_key(a,b):
    # Real trace value as sign and reduced square, sufficient at V=I.
    d=a*a+b*b;q=gcd(a*a,d)
    return (0 if a==0 else (1 if a>0 else -1),a*a//q,d//q)
@lru_cache(None)
def edge_weight_key(cn):
    ar=sum(w*POW[k+24][0] for k,w in cn)
    ai=sum(w*POW[k+24][1] for k,w in cn)
    # native usesBest: ||mean|| >1/2, exact integer inequality.
    if 4*(ar*ar+ai*ai)>(W0*5**24)**2:
        a,b=ray(ar,ai)
        return (( (a,b),W0),), ((projected_key(a,b),W0),), False
    mass=Counter()
    mass_i=Counter()
    for k,w in cn:
        a,b=ray(*POW[k+24])
        mass[(a,b)]+=w
        mass_i[projected_key(a,b)]+=w
    return tuple(sorted(mass.items())), tuple(sorted(mass_i.items())), True

def support(d,h,ax,sl,tl):
    # At identical key every x has identical frames for every original state (verified).
    C={}
    for i,(xs,w) in enumerate(zip(X,WT)):
        p,q=phase(xs[0],d[0]),phase(xs[0],h[0])
        gates=tuple((xs[j]%6==d[j],xs[j]%6==h[j]) for j in (1,2,3))
        link=(phase(xs[0]+3,d[0])-p)*all(g[0] for g in gates) if ax==0 else 0
        key=(p,q,gates,link)
        if key not in C:C[key]=[i,0,link]
        else:
            oi=C[key][0]
            assert all(a[i]==a[oi] for a,_ in sl)
            assert all(a[i]==a[oi] for a,_ in tl)
        C[key][1]+=w
    o=tuple(tuple(v) for v in C.values())
    assert sum(a[1] for a in o)==W0
    return o

def edge(v,ax):
    h=cb(v,ax);d,t=Ds[v],Ds[h]
    sl,tl=classes(d),classes(t)
    sp=support(d,t,ax,sl,tl)
    modes=[[],[]]; fb=0
    for a,_ in sl:
        rr=[[],[]]
        for b,_ in tl:
            cnt=Counter()
            for i,m,link in sp:
                k=a[i]+link-b[i]
                assert -24<=k<=24
                cnt[k]+=m
            g,j,is_fallback=edge_weight_key(tuple(sorted(cnt.items())))
            fb+=is_fallback
            rr[0].append(g);rr[1].append(j)
        for k in range(2):modes[k].append(tuple(rr[k]))
    return tuple(tuple(q) for q in modes),len(sp),fb

def quotient(vals,mode):
    sizes=[]
    for v in range(16):
        coeff=[vals[v,axis][mode] for axis in range(4)]
        coeff += [tuple(zip(*vals[cb(v,axis),axis][mode])) for axis in range(4)]
        profiles=set(tuple(mat[s] for mat in coeff) for s in range(58))
        sizes.append(len(profiles))
    return sizes

def main():
    vals={}; blocks=Counter(); fallback=0
    for v in range(16):
      for ax in range(4):
        z,k,f=edge(v,ax);vals[v,ax]=z;blocks[k]+=1;fallback+=f
    print("compressed x blocks per edge:",blocks)
    print("exact fallback class-pair count:",fallback)
    print("distinct exact oriented factor matrices (arbitrary fixed V):",len({z[0] for z in vals.values()}))
    print("distinct exact oriented factor matrices (common V=I):",len({z[1] for z in vals.values()}))
    for mode in (0,1):
       q=quotient(vals,mode);assert q==[58]*16;print("simultaneous incident row/column quotient",mode,q)
    assert fallback==4596 and blocks=={24:24,36:24,32:16}
    print("full support by original K>0, no sparse zero elimination justified")
if __name__=="__main__":main()
