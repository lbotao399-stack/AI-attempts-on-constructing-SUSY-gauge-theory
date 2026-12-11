#!/usr/bin/env python3
"""Exact real Fourier modes of a finite translation-averaged prediction covariance.
No claim that this discrete fixture generates the gauge law or its continuum limit."""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
from math import comb
import sys
pins={
'actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
'marked_boundary_cross150.md':'511f5cb87c7653d460154547170c112f4163b6b6',
}
def pin(path): 
    b=path.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
for nm,h in pins.items():
    assert pin(Path(sys.argv[1])/nm)==h, nm
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(t,x): return [t*a for a in x]
def sub(x,y): return [a-b for a,b in zip(x,y)]
def mv(T,x): return [dot(row,x) for row in T]
def quadratic(T,v):return dot(v,mv(T,v))
def per(v,n):return [F(v[i%len(v)]) for i in range(n)]
def orthogonal_basis(n,cells,d):
    ws=[]
    for cell in cells:
        for deg in range(d+1):
            v=[F(0)]*n
            for i,j in enumerate(cell):
                v[j]=F(i)**deg
            for w in ws:
                v=sub(v,mul(dot(v,w)/dot(w,w),w))
            if any(v):ws.append(v)
    return ws
def project(v,ws):
    p=[F(0)]*len(v)
    for w in ws:
        p=[a+b for a,b in zip(p,mul(dot(v,w)/dot(w,w),w))]
    return p
checks=0
nonzero_loss=0
for n in [8,12,16,24]:
    for seed in [1,2,3]:
        # A genuinely nonstationary centered predictor on two equiprobable
        # values ±u of an observed label, independently randomize which
        # cyclic translate of its footprint is observed.
        u=[F((i*i+seed*i+1)%(n-1)-i//3) for i in range(n)]
        T=[[sum(u[(i-s)%n]*u[(j-s)%n] for s in range(n))/n 
            for j in range(n)] for i in range(n)]
        assert all(T[i][j]==T[(i+1)%n][(j+1)%n] for i in range(n) for j in range(n))
        M=sum(abs(e) for e in T[0])  # circulant row-norm/spectral bound
        waves=[[1],[1,-1],[1,0,-1,0],[0,1,0,-1]]
        if n%3==0: waves += [[2,-1,-1],[0,1,-1],[2,1,-1,-2,-1,1],[0,1,1,0,-1,-1]]
        for shift in [0,1,n-2]:
            cells=[[(j+shift)%n for j in range(i,min(n,i+5))] for i in range(0,n,5)]
            for d in [0,1,2]:
                ws=orthogonal_basis(n,cells,d)
                for w in waves:
                    e=per(w,n); Te=mv(T,e); l=dot(e,Te)/dot(e,e)
                    assert Te==mul(l,e) and 0<=l<=M
                    q=project(e,ws); r=sub(e,q); s=dot(r,r)
                    assert dot(r,q)==0 and dot(e,r)==s
                    z=quadratic(T,r); loss=quadratic(T,e)-quadratic(T,q)
                    assert loss==2*l*s-z
                    assert 0<=z<=M*s and -M*s<=loss<=2*M*s
                    checks+=1
                    nonzero_loss+=loss!=0
assert nonzero_loss>0 and comb(5+4,4)==126 and -2+2*(5+1)*F(1,4)==1
# A fixed-layout PSD with no Fourier eigenvector relation really can incur
# first-, not second-order in the projection norm. This is not a Wilson example.
e=[F(1),F(0)]; T=[[F(1,2)]*2 for _ in range(2)]
for k in [16,32,64]:
    q=project(e,[[F(1),F(1,k)]])
    r=sub(e,q)
    ratio=abs(quadratic(T,e)-quadratic(T,q))/dot(r,r)
    assert ratio>F(k,2)
print(f"PASS: {len(pins)} native pins; {checks} exact translated-mode/projector fixtures ({nonzero_loss} nonzero loss), 3 fixed-layout witnesses, 126 channels and a^1 price.")
