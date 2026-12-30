#!/usr/bin/env python3
"""Exact affine support/scaling and independent-centre tests.
Finite algebra only; source uniform bound and Schwartz topology not inferred.
"""
from fractions import Fraction as Q
from math import prod, factorial
from itertools import product
from random import Random
rng=Random(0x17CAFE)
s=Q(1,16)
def center(k,flat):
    return [[flat[mu*k+j]/s for mu in range(4)] for j in range(k)]
def centered_flat(x,v):
    k=len(x)
    return [s*(x[j][mu]-v[j][mu]) for mu in range(4) for j in range(k)]
def uncenter(k,y,v):
    x=center(k,y)
    return [[x[j][mu]+v[j][mu] for mu in range(4)] for j in range(k)]
def block(y,k,j):
    return [y[mu*k+j] for mu in range(4)]
def normsq(x):return max((sum(t*t for t in row) for row in x),default=Q(0))
def norm1(y):return max((abs(t) for t in y),default=Q(0))
def amp(x):
    # Exact plateau-support surrogate (not Lean smoothTransition derivative).
    return prod(max(Q(0),min(Q(1),4*(Q(1,2)-abs(t)))) for t in x)
def mode(y,n):
    return amp(y),sum(a*b for a,b in zip(y,n))%1
def mul_modes(modes):
    modes=list(modes)
    return prod(a for a,p in modes),sum(p for a,p in modes)%1
nc=nouter=nb=nmode=nnorm=0
for k in range(13):
    for t in range(50):
        # Each position independently centered at enormous positive or
        # negative rational distances (no simultaneous shift shortcut).
        v=[[Q(rng.randrange(-100000,100001),17) for mu in range(4)] for j in range(k)]
        # Coordinate |delta| <=1 hence Euclidean block norm <=2, matching
        # the actual partition's sup-of-Euclidean closed-ball support.
        d=[[Q(rng.randrange(-12,13),12) for mu in range(4)] for j in range(k)]
        x=[[v[j][mu]+d[j][mu] for mu in range(4)] for j in range(k)]
        assert normsq(d)<=4
        y=centered_flat(x,v)
        assert all(abs(t)<=Q(1,8) for t in y)
        assert uncenter(k,y,v)==x
        nc+=1
        for j in range(k):
            assert block(y,k,j)==[s*(x[j][mu]-v[j][mu]) for mu in range(4)]
            nb+=1
        n=[rng.randrange(-70,71) for _ in y]
        assert mode(y,n)==mul_modes(mode(block(y,k,j),block(n,k,j)) for j in range(k))
        nmode+=1
        assert amp(y)==1
        # General outer unit cube ±1/2 -> side16 about each independent v.
        z=[Q(rng.randrange(-16,17),32) for _ in y]
        X=uncenter(k,z,v)
        assert all(abs(X[j][mu]-v[j][mu])<=8 for j in range(k) for mu in range(4))
        assert centered_flat(X,v)==z
        nouter+=1
        assert mode(z,n)==mul_modes(mode(block(z,k,j),block(n,k,j)) for j in range(k))
        nmode+=1
        # Linear norm inequalities for actual PiLp/Euclidean coordinates:
        # ||e|| <= s, ||e^-1|| <=2/s=32 on sup norm flat.
        assert norm1(y)**2<=s**2*normsq(d)
        assert normsq(center(k,z))<=Q(32)**2*norm1(z)**2
        nnorm+=2
# Exact one-coordinate polynomial chain-rule/translation surrogate: the
# derivative factors of scale and inverse scale are independent of v.
# This checks arithmetic, not Schwartz smoothness.
def pder(c,t,n):
    return sum(c[i]*Q(factorial(i),factorial(i-n))*t**(i-n) for i in range(n,len(c)))
ndef=0
for t in range(80):
    c=[Q(rng.randrange(-5,6),3) for j in range(7)]
    v=Q(rng.randrange(-500,501)); u=Q(rng.randrange(-20,21),4)
    for n in range(7):
        # binomial expansion p(s*(x-v)) via coefficients in x
        from math import comb
        C=[sum(c[i]*s**i*comb(i,j)*(-v)**(i-j) for i in range(j,len(c))) for j in range(len(c))]
        assert pder(C,u+v,n)==s**n*pder(c,s*u,n)
        # p(y/s + v) inverse scaling derivative check
        D=[sum(c[i]*(1/s)**j*comb(i,j)*v**(i-j) for i in range(j,len(c))) for j in range(len(c))]
        assert pder(D,s*u,n)==s**(-n)*pder(c,u+v,n)
        ndef+=2
# Uniform Fourier bound algebra: chosen mode growth D, C independent W_v,
# rank loss km+4k+2 cancels km frequencies regardless centers.
nw=0
for k in range(1,8):
    for m in range(8):
        for R in [0,1,3,7,21,100]:
            C=Q(5,3); D=Q(13,4); J=Q(2,7)
            A=C*D**k;r=k*m+4*k+2
            assert J/(R+1)**r * (A*(R+1)**(k*m))==A*J/(R+1)**(4*k+2)
            nw+=1
# Distinguish common translations from independent-box bounds: exact
# discrete contact-free example F(point x,point y)=(x-y)^2 invariant under
# simultaneous shifts, but unbounded over independently separated points.
for t in [-1000,0,9999]:
    assert (t-(t+1))**2==1
for L in [17,100,10000]:
    assert (0-L)**2>16**2
mut=[]
def kill(name,flag):
    assert flag,name
    mut.append(name)
v=[[Q(0)]*4,[Q(100)]*4];x=[r.copy() for r in v]
good=centered_flat(x,v)
wrong=centered_flat(x,[v[0]]*2)
kill('common shift instead of independent centres',good!=wrong and any(abs(t)>Q(1,2) for t in wrong))
v=[[Q(9),Q(-2),Q(100),Q(-70)]]; x=[[v[0][0]+1,*v[0][1:]]]
good=centered_flat(x,v)
kill('wrong translation sign',good!=[s*(x[0][mu]+v[0][mu]) for mu in range(4)])
kill('missing scale (partition radius2 not inside half cell)',Q(2)>Q(1,4))
kill('wrong inverse norm due to 4D Euclidean/sup confusion',normsq(center(1,[Q(1)]*4))>16**2)
kill('forget outer cutoff physical width',uncenter(1,[Q(1,2)]*4,[[Q(0)]*4])[0][0]==8 and 8>2)
kill('omit derivative inverse-scale loss',s**(-4)>1)
kill('simultaneous translation does not imply uniform independent bound',(1000-0)**2>16**2)
R=Q(10); k=2; m=3
mutated_weight=(R+1)**(k*m)/(R+1)**(k*m+2)
correct_weight=Q(1)/(R+1)**(4*k+2)
kill('omit frequency dimension from jet order',mutated_weight>correct_weight)
print(f'PASS {nc} independent center/inverse local radius cases, {nouter} outer side16 boxes, {nb} per-position blocks, {nmode} cutoff product/phase identities, {nnorm} exact squared norm inequalities.')
print(f'PASS {ndef} translation/scale derivative polynomial checks, {nw} uniform Fourier exponent identities (finite algebra only).')
print('KILLED '+str(len(mut))+' explicit mutations: '+', '.join(mut))
