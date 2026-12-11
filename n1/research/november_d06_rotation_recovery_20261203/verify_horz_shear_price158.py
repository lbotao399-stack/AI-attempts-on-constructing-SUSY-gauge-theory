"""Exact finite probes for the literal E14 shear geometry, not a Gibbs simulation."""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
from random import Random
from sys import argv

PINS = {
    "covariant_translation_stress_dec09.md": "c0622959cf28b586e86b71bf18abdea4ca146998",
    "single_shear152.md": "660d61a5ebbb486f89918d2a2c01637cad5f91cf",
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "mask_gap154.md": "199289fca28db4431575d9f1cfdf02c29449ab5c",
    "relative_dense_heat157.md": "c20b65dc98efb3ad37268d173e7770dd4aedcece",
}
dirs = [Path(p) for p in argv[1:]]
for name, expected in PINS.items():
    file = next((d / name for d in dirs if (d / name).exists()), None)
    assert file is not None, name
    data = file.read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == expected

E = tuple((0,)*i+(1,)+(0,)*(3-i) for i in range(4))
zero = (0,)*4
sub = lambda a,b: tuple(x-y for x,y in zip(a,b))
add = lambda a,b: tuple(x+y for x,y in zip(a,b))
mod = lambda a,n: tuple(x%n for x in a)
scale = lambda a,c: tuple(c*x for x in a)
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
conj = lambda a: a[:1]+scale(a[1:],-1)
im = lambda a: (0,)+a[1:]
qprod = lambda x,y: (
    x[0]*y[0] - dot(x[1:],y[1:]),
    x[0]*y[1]+x[1]*y[0]+x[2]*y[3]-x[3]*y[2],
    x[0]*y[2]+x[2]*y[0]+x[3]*y[1]-x[1]*y[3],
    x[0]*y[3]+x[3]*y[0]+x[1]*y[2]-x[2]*y[1],
)
def many(seq):
    a = E[0]
    for b in seq:
        a=qprod(a,b)
    return a

def oriented_path(vs,n):
    outs=[]
    for a,b in zip(vs,vs[1:]+vs[:1]):
        d=sub(b,a)
        if d in E:
            outs.append(((mod(a,n),E.index(d)),1))
        else:
            d=scale(d,-1)
            outs.append(((mod(b,n),E.index(d)),-1))
    return outs

def clovers(x,mu,nu,n):
    cs=[]
    g, h=E[mu],E[nu]
    for i in (0,1):
        for j in (0,1):
            low = sub(sub(x,scale(g,i)),scale(h,j))
            v=[low,add(low,h),add(add(low,h),g),add(low,g)]
            k=v.index(x)
            cs.append(oriented_path(v[k:]+v[:k],n))
    return cs

def four(x,mu,nu,n):
    return oriented_path([x,add(x,E[mu]),add(add(x,E[mu]),E[nu]),add(x,E[nu])],n)

geom=0
for n in (6,8,10,14):
    for mu in range(4):
        for nu in range(4):
            if mu==nu: continue
            seen=set()
            for x in ((0,0,0,0), (n-1,)*4, (0,n-1,0,n-1), (n-1,0,n-1,0)):
                y=add(x,E[mu])
                z=add(x,E[nu])
                w=add(y,E[nu])
                r=(mod(sub(sub(x,E[mu]),E[nu]),n),nu)
                occurrences=[[b for f in clovers(k,mu,nu,n) for b,s in f].count(r)
                             for k in (x,y,z,w)]
                assert occurrences==[1,0,0,0]
                assert r not in {b for b,s in four(x,mu,nu,n)}
                geom+=1
            for i in range(0,n,2):
                for j in range(0,n,2):
                    x=add(scale(E[mu],i),scale(E[nu],j))
                    s={b for b,t in four(x,mu,nu,n)}
                    assert not s&seen
                    seen.update(s)

rng=Random(158)
def sample():
    t=[F(rng.randint(-3,3),rng.randint(1,4)) for _ in range(3)]
    d=dot(t,t)
    return (F(1-d,1+d),)+scale(tuple(t),F(2,1+d))

def checker(n,mu,nu,x,held,pivot_val):
    get=lambda b: pivot_val if b==held["pivot"] else held[b]
    def link(b,s):
        return get(b) if s==1 else conj(get(b))
    def clover(x):
        ans=zero
        for p in clovers(x,mu,nu,n):
            ans=add(ans,scale(im(many(link(b,s) for b,s in p)),F(1,4)))
        return ans
    def eps(x):
        return held["eps"][mod(x,n)]
    g=E[mu]
    def tangent(b):
        a,j=b
        if j==nu: return zero
        assert j==mu
        y=add(a,g)
        u=get(b)
        return scale(add(scale(clover(a),eps(a)),
                         scale(many((u,clover(y),conj(u))),eps(y))),F(1,2))
    p=four(x,mu,nu,n)
    val=many(link(b,s) for b,s in p)
    norm2=0
    Y=0
    gauge=0
    for i,(b,s) in enumerate(p):
        a,j=b
        v=add(a,E[j])
        t=many((get(b),held["vert"][mod(v,n)],conj(get(b))))
        vert=sub(held["vert"][a],t)
        def diff(tn):
            der=qprod(tn,get(b)) if s==1 else scale(qprod(conj(get(b)),tn),-1)
            return many([link(*a) for a in p[:i]]+[der]+[link(*a) for a in p[i+1:]])[0]
        Y+=diff(tangent(b))
        gauge+=diff(vert)
        norm2+=sum(diff(E[j])**2 for j in (1,2,3))
    assert gauge==0 and norm2==4*dot(im(val),im(val))
    [wp]=[f for f in clovers(x,mu,nu,n) if any(b==held["pivot"] for b,s in f)]
    W=many(link(b,s) for b,s in wp)
    return Y, W, val, norm2

for k in range(128):
    n=6+(k%4)*2
    mu=k%4
    nu=(mu+1+(k//4)%3)%4
    x=tuple(rng.randrange(n) for _ in range(4))
    c=[x,add(x,E[mu]),add(x,E[nu]),add(add(x,E[nu]),E[mu])]
    p=four(x,mu,nu,n)
    bonds={b for b,s in p}
    bonds.update(b for a in c for f in clovers(a,mu,nu,n) for b,s in f)
    held={b:sample() for b in sorted(bonds)}
    held["pivot"]=(mod(sub(sub(x,E[mu]),E[nu]),n),nu)
    held["eps"]={mod(a,n):F(rng.randint(-5,5),7) for a in c}
    held["vert"]={mod(a,n):im(sample()) for a in c}
    ys,W, val, leng=checker(n,mu,nu,x,held,sample())
    yp,U,va2,len2=checker(n,mu,nu,x,held,sample())
    assert va2==val and len2==leng
    eps=held["eps"][mod(x,n)]
    assert ys-yp == -eps*dot(im(val),im(sub(W,U)))/8
    row=[]
    y1,*_=checker(n,mu,nu,x,held,E[0])
    ym,*_=checker(n,mu,nu,x,held,scale(E[0],-1))
    row.append((y1-ym)/2)
    for j in (1,2,3):
        y1,*_=checker(n,mu,nu,x,held,E[j])
        ym,*_=checker(n,mu,nu,x,held,scale(E[j],-1))
        row.append((y1-ym)/2)
    assert dot(row,row)==eps**2*leng/256

assert -6+F(41,60)==-F(319,60) and -6+F(41,60)+4==-F(79,60)
print(f"Pinned {len(PINS)} parents; {geom} periodic incidence configurations, 128 exact noncommuting quaternion geometry/trace/pure-gauge/linear-price fixtures; scales checked. No Gibbs or infinite-volume inference.")
