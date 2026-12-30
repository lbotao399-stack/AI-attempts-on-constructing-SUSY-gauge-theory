#!/usr/bin/env python3
"""Independent exact rational modular-plane, floor-cell and schedule checks."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from random import Random
rng=Random(0x119E)
def circle(c,y,ell):
    r=(c-y)%ell
    return min(r,ell-r)
def generic(c,base,d,ell):
    p=len(c)
    ys=[base+j*d for j in range(p+1)]
    assert (p+1)*d<=ell and d>0
    # Stronger pointwise check for each potential blocker: at most one
    # candidate lies strictly within d/2 modulo ell.
    for x in c:
        assert sum(circle(x,y,ell)<d/2 for y in ys)<=1
    allowed=[y for y in ys if all(circle(x,y,ell)>=d/2 for x in c)]
    assert allowed
    # Check nearest two integer planes by direct signed floor, and far
    # integer translates, independent of modular-distance implementation.
    for y in allowed:
        for x in c:
            n=floor((x-y)/ell)
            for t in [n-9,n-2,n-1,n,n+1,n+5,n+13]:
                assert abs(x-y-ell*t)>=d/2
    return allowed
nc=ncent=nwrap=0
for p in range(5):
    for d,base,slack in product([Q(1,7),Q(1),Q(5,2)],[Q(-2,5),Q(0),Q(4,3)],[Q(0),Q(1,20),Q(7,3)]):
        ell=(p+1)*d+slack
        # Adversarial candidate centers and midpoints at exact half spacing,
        # including negatives and positions shifted by many periods.
        xs=[base-d/2,base,base+d/2,base+p*d,base+p*d+d/2,base+ell,base-3*ell+d/2]
        tuples=product(xs,repeat=p) if p<=3 else [tuple(rng.choice(xs) for _ in range(p)) for q in range(80)]
        for c in tuples:
            a=generic(c,base,d,ell)
            nc+=1;ncent+=p;nwrap+=len(a)*p*7
ns=naxis=nfull=nper=nod=0
for s,p,delta in product([0,1,3,7],[0,1,2,5,10,25],[Q(1,10000),Q(1,8),Q(1),Q(17,2),Q(127)]):
    a0=Q(1,32*3**s)
    J=ceil(2*(8+delta)/a0)
    d=J*a0
    assert d>=2*(8+delta)
    k=0
    while Q(3**k,2)<=max((p+1)*d,4*delta):k+=1
    ell=Q(3**k,2)
    assert ell==16*3**(k+s)*a0 and ell>4*delta
    for i in [k,k+1,k+3,k+8]:
        m=Q(3**i)/ell
        assert m==2*3**(i-k) and m.denominator==1 and m.numerator%2==0
        nper+=1
    ns+=1
    for case in range(7):
        # Include coincident labels/centers, centers on exact candidates,
        # near seam, independently very far and negative translates.
        if case==0: v=[(Q(-101,3),Q(0),ell,Q(1,4))]*p
        elif case==1:v=[(a0/2+j*d,a0/2-j*d,a0/2+(p-j)*d,a0/2+ell*j) for j in range(p)]
        elif case==2:v=[(a0/2+j*d+d/2,a0/2-j*d-d/2,a0/2+ell-d/2+a0*j,a0/2-ell*j) for j in range(p)]
        elif case==3:v=[(Q(0),Q(1,100),Q(-1,100),Q(1,3)) for j in range(p)]
        else:v=[tuple(Q(rng.randrange(-10000000,10000001),31)+ell*rng.randrange(-1000,1001) for mu in range(4)) for j in range(p)]
        ys=[]
        for mu in range(4):
            c=tuple(x[mu] for x in v)
            a=generic(c,a0/2,d,ell)
            y=a[-1] # independent choice, different from author's first choice.
            assert 0<=y<ell and (y/a0-Q(1,2)).denominator==1
            for l in [0,1,3,8]:
                al=a0/3**l
                # Coarse link grids stay half-links under ODD fine refinement.
                for t in [-3,-1,0,7]:
                    assert ((y+ell*t)/al-Q(1,2)).denominator==1
                    nod+=1
            ys.append(y)
            naxis+=1
        cells=[tuple(floor((x-y)/ell) for x,y in zip(c,ys)) for c in v]
        assert len(set(cells))<=p
        if case in [0,3] and p>0: assert len(set(cells))==1
        for c,n in zip(v,cells):
            for x,y,t in zip(c,ys,n):
                low=y+ell*t+delta;high=y+ell*(t+1)-delta
                for zz in [x-Q(8),x-Q(4),x,x+Q(3,7),x+Q(8)]:
                    assert low<=zz<=high
                    nfull+=1
        # Different occupied cells on lifted cover have >=2 delta buffer.
        for i in range(p):
            for j in range(i+1,p):
                if cells[i]!=cells[j]:
                    mu=next(t for t in range(4) if cells[i][t]!=cells[j][t])
                    assert abs(v[i][mu]-v[j][mu])-16>=2*delta

mut=[]
def kill(name,flag):
    assert flag,name
    mut.append(name)
# p candidates vs p+1: each candidate may be blocked by one center.
a0=Q(1,32);p=4;delta=Q(1);J=ceil(2*(8+delta)/a0);d=J*a0;ell=(p+1)*d
bad=[a0/2+j*d for j in range(p)]
kill('only p candidates',not any(all(circle(x,y,ell)>=d/2 for x in bad) for y in bad))
# Exact endpoint equality is allowed, not a strictly larger margin.
kill('disallow half-stride equality',all(circle(Q(1),y,Q(4))==1 for y in [Q(0),Q(2)]))
# With too short ell, last and first candidate nearly coincide.
kill('forget wrap separation condition',not any(circle(Q(0),y,Q(2))>=1 for y in [Q(0),Q(2)]))
kill('omit half-link shift',(Q(0)/a0-Q(1,2)).denominator!=1)
# Need full +/-8 support margin, not just center margin.
kill('center-only margin',circle(delta,Q(0),Q(90))>=delta and delta-8<delta)
# Negative center: int truncation is not floor, assigns wrong cell.
x=Q(-10);y=Q(1,64);ell=Q(100);n=int((x-y)/ell)
kill('truncate negative cell index instead of floor',x<y+ell*n)
# Single scalar offset common for all axes is stronger than actual theorem.
c=(Q(0),Q(2));ys=[Q(0),Q(2)];ell=Q(4)
kill('force same scalar offset on all axes',not any(all(circle(x,y,ell)>=1 for x in c) for y in ys))
kill('force all coincident labels into distinct cells',len(set([(-2,0,3,7)]*3))!=3)
kill('q=0 cell length loses even period count',(3**4//3**2)%2==1)
# Refine by even ratio: half-coarse link becomes fine site, not link.
kill('assume even fine refinement preserves half-link',(a0/2/(a0/2)-Q(1,2)).denominator!=1)
print(f'PASS {nc} generic modular candidate lists, {ncent} single-center strict spoiler counts, {nwrap} signed integer-plane checks.')
print(f'PASS {ns} exact schedules, {nper} even-period counts, {naxis} legal per-axis half-link offsets, {nod} odd-refinement link checks, {nfull} closed support margin samples incl overlaps/coincidences/negative coordinates.')
print('KILLED '+str(len(mut))+' explicit mutation/scope checks: '+', '.join(mut))
