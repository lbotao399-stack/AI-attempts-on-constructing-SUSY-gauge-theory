#!/usr/bin/env python3
"""Exact color invariant Hilbert coefficients of actual radial jet polynomials and Smooth.Free quotient."""
from math import comb
from collections import defaultdict
import argparse

def boson_full(r): return 4*comb(r+4,3)-comb(r+5,3)
def boson_free(r): return 2*(r+1)*(r+3)
def spin_full(r): return 4*comb(r+3,3)
def spin_free(r): return 4*comb(r+2,2)

def counts(W,free):
    tab={(0,0):1}
    for deg, fermion, mult in [(4+2*r,False,(boson_free if free else boson_full)(r)) for r in range(W//2+1) if 4+2*r<=W]+[(3+2*r,True,(spin_free if free else spin_full)(r)) for r in range(W//2+1) if 3+2*r<=W]:
        for q in (-1,0,1):
            out=defaultdict(int)
            for (w,z),c in tab.items():
                for j in range((W-w)//deg+1):
                    if fermion and j>mult: break
                    x=comb(mult,j) if fermion else comb(mult+j-1,j)
                    out[w+j*deg,z+j*q]+=c*x
            tab=out
    return [tab.get((w,0),0)-tab.get((w,1),0) for w in range(W+1)]

def main():
    p=argparse.ArgumentParser();p.add_argument('--max-weight',type=int,default=24);a=p.parse_args();W=a.max_weight
    f=counts(W,False);g=counts(W,True)
    assert f[:min(W+1,11)]==[1,0,0,0,0,0,6,24,85,196,460][:min(W+1,11)]
    assert all(x>=y>=0 for x,y in zip(f,g))
    print('2w total freeim null cumulative-null')
    cum=0
    for i,(x,y) in enumerate(zip(f,g)):
        cum+=x-y
        print(i,x,y,x-y,cum)
if __name__=='__main__':main()
