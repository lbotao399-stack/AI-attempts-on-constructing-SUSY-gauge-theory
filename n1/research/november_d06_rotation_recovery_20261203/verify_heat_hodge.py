#!/usr/bin/env python3
"""Exact finite R95 checks; not a test of any stochastic scaling limit."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb

D=4
def plus(a, b): return tuple(x+y for x,y in zip(a,b))
zero=(0,)*D
def step(i,s): return tuple(s if a==i else 0 for a in range(D))
def add(*maps):
    z=defaultdict(int)
    for m in maps:
        for k,v in m.items(): z[k]+=v
    return {k:v for k,v in z.items() if v}
def scale(m,a):
    return {k:a*v for k,v in m.items() if a*v}
def derivative(m,adjoint=False):
    """Cochain component (orientation J, base z, color a) -> forward d or adjoint."""
    out=defaultdict(int)
    for (j,z,a),v in m.items():
        for i in (j if adjoint else (t for t in range(D) if t not in j)):
            l=tuple(k for k in j if k!=i) if adjoint else tuple(sorted(j+(i,)))
            c=(-1)**sum(k<i for k in j)
            # (D_i f)(z)=f(z+e_i)-f(z); transpose reverses the shift.
            out[l,plus(z,step(i,1 if adjoint else -1)),a]+=c*v
            out[l,z,a]-=c*v
    return {k:v for k,v in out.items() if v}
def heat16_hist(x):
    y=defaultdict(int)
    for z,c in x.items():
        y[z]+=8*c
        for i in range(D):
            for s in (-1,1): y[plus(z,step(i,s))]+=c
    return dict(y)
hist=[{zero:1}]
for _ in range(8):hist.append(heat16_hist(hist[-1]))
def field(hist,j,org,a):
    return {(j,plus(org,z),a):v for z,v in hist.items()}

num=0
for n in range(1,6):
    g={}
    for b in range(n):g=add(scale(g,16),hist[b])
    for j in combinations(range(4),2):
        for c in range(3):
            x=(c,1-c,-2,0)
            u=field({zero:16**n},j,x,c)
            z=field(g,j,x,c)
            h=derivative(z,True);t=derivative(z,False)
            h1=derivative(h);t1=derivative(t,True)
            assert add(h1,t1,field(hist[n],j,x,c))==u
            assert not derivative(h1) and not derivative(t1,True)
            assert all(sum(abs(zi-xi) for zi,xi in zip(pt,x))<=n+1 for _,pt,_ in (*h,*t))
            assert sum(map(abs,h.values()))+sum(map(abs,t.values()))<=8*n*16**n
            num+=1
print('exact staggered finite-support Hodge/color reconstructions:',num)

# All four transverse slice layers, both signs, no continuum approximation.
groups=0
for n,w in enumerate(hist):
    mass=16**n; assert sum(w.values())==mass
    for a in range(4):
        lines=defaultdict(lambda:defaultdict(int))
        for z,v in w.items():
            y=z[:a]+z[a+1:]; lines[y][z[a]]+=v
        l1shift=layer0=sumlen=sumlen2=ab=var=0
        for z,v in w.items(): ab+=abs(z[a])*v; var+=z[a]**2*v
        for line in lines.values():
            r=max(abs(x) for x in line)
            l1shift+=sum(abs(line[i]-line[i-1]) for i in range(-r,r+2))
            for b in range(r+1):
                assert line[-b]==line[b]>=line[b+1]
                c=line[b]-line[b+1]; l=2*b+1
                layer0+=c;sumlen+=c*l;sumlen2+=c*l*l
        binmix=sum(Q(comb(n,m)*3**(n-m),4**n)*Q(comb(2*m,m),4**m) for m in range(n+1))
        assert Q(layer0,mass)==binmix and l1shift==2*layer0
        assert sumlen==mass and sumlen2==4*ab+layer0
        assert Q(var,mass)==Q(n,8) and ab*ab<=var*mass
        assert all(sum(abs(t) for t in z)<=n for z in w)
        groups+=1
print('lazy-binomial/shift/Abel-layer groups:',groups)

# Finite Fourier heat/projector smoothing on all 2^4 real symbol modes.
# Gaussian-rational 4-grid transverse projector already tested in R94.
mode_checks=0
from itertools import product
for eps in product((1,-1),repeat=4):
    w=tuple(Q(x-1) for x in eps); lam=sum(x*x for x in w);k=1-lam/16
    for n in range(1,12):
        g=sum(k**j for j in range(n))/16
        for i,j in combinations(range(4),2):
            q=w[i]**2+w[j]**2
            p=q/lam if lam else Q(0)
            assert q*g==p*(1-k**n)
            assert abs(p*k**n)<=k**n and 0<=k<=1
            mode_checks+=1
print('exact real Fourier heat/projector diagonal checks:',mode_checks)

# Gaussian Stein fourth recurrence tested against independent finite rational atoms
# matching moments 0..4 (atoms ±2 weight 1/12 each; ±1 weight 1/6 each; 0 weight 1/2).
atoms=((Q(-2),Q(1,12)),(Q(-1),Q(1,6)),(Q(0),Q(1,2)),(Q(1),Q(1,6)),(Q(2),Q(1,12)))
def samplemoment(labels):
    return sum(a*b*c*prod0([fv(i,X,Y,Z) for i in labels])
               for X,a in atoms for Y,b in atoms for Z,c in atoms)
def prod0(x):
    p=1
    for y in x:p*=y
    return p
def fv(i,x,y,z):return (x,2*x-y,y+3*z,z-x)[i]
def cov(i,j):
    A=((1,0,0),(2,-1,0),(0,1,3),(-1,0,1))
    return sum(a*b for a,b in zip(A[i],A[j]))
rec=0
for l in list(product(range(4),repeat=4))[::3]:
    rhs=sum(cov(l[0],l[k])*cov(*[l[i] for i in (1,2,3) if i!=k]) for k in (1,2,3))
    assert samplemoment(l)==rhs
    rec+=1
print('degree-four Ward recurrence exact atom moment checks:',rec)
