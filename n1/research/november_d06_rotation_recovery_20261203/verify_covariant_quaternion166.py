#!/usr/bin/env python3
"""Exact second jets of oriented SU(2) products, including inverse factors."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(166)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(*aa):return tuple(sum(a[j] for a in aa) for j in range(len(aa[0])))
def mulscalar(s,a):return tuple(s*x for x in a)
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def mul(a,b):
    s,v=a[0],a[1:]
    t,w=b[0],b[1:]
    return (s*t-dot(v,w),)+add(mulscalar(s,w),mulscalar(t,v),cross(v,w))
one=(1,0,0,0)
def conj(a): return a[:1]+mulscalar(-1,a[1:])
def adj(a,v): return mul(mul(a,(0,)+v),conj(a))[1:]
def unit():
    v=tuple(Q(rng.randint(-5,5),3) for _ in range(3))
    s=dot(v,v)
    return ((1-s)/(1+s),)+mulscalar(2/(1+s),v)
def jet_mult(a,b):
    return (mul(a[0],b[0]), add(mul(a[1],b[0]),mul(a[0],b[1])), add(mul(a[2],b[0]),mulscalar(2,mul(a[1],b[1])),mul(a[0],b[2])))
for _ in range(81):
    u=[unit() for _ in range(4)]
    a=[tuple(Q(rng.randint(-3,3),2) for _ in range(3)) for _ in range(4)]
    for flags in product((False,True),repeat=4):
        prodq=one; jets=(one,(0,)*4,(0,)*4); w=[]
        for U,v,inverse in zip(u,a,flags):
            d=(0,)+v
            if inverse:
                B=conj(U); tangent=mulscalar(-1,adj(B,v))
                J=(B,mul(B,mulscalar(-1,d)),mul(B,mul(d,d)))
            else:
                B=U;tangent=v
                J=(B,mul(d,B),mul(mul(d,d),B))
            w.append(adj(prodq,tangent));prodq=mul(prodq,B)
            jets=jet_mult(jets,J)
        s=add(*w)
        torque=add(*(cross(w[i],w[j]) for i in range(4) for j in range(i+1,4)))
        assert prodq==jets[0]
        assert -jets[2][0]==prodq[0]*dot(s,s)+2*dot(prodq[1:],torque)
print("R166: 1296 exact rational quaternion oriented-face Hessian jets PASS")
