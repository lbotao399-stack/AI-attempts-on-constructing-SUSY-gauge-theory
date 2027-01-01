#!/usr/bin/env python3
"""EXPLORATORY native fixed-J soft limit scalar quadrature; NOT certified.

Companion: E10-2-passive-startup-wave-path-relative-perimeter-limit-candidate-dec27.md.
J=6 is the smallest allowed fixed smoothing index in Spin history74bd292...
§1, so m=J-1=5 for the actual smooth spin column. November PDF §7.1 p37
permits the uniform frame patch side (2J+6)L rounded odd, whose fixed-J
large-L 1D characteristic is a(t)=sinc((2J+6)t/2). We choose precisely
this admitted patch family for the diagnostic. The actual selected
varying-index Common history need not have J=6 at its finest level,
nor this exact patch choice. Thus fixed J=6 asymptotic is a source-model
diagnostic, NOT evaluation of the actual trajectory or any physical
score. Finite alias truncations and midpoint quadrature error are not
certified. No sign theorem or full drift inference.
"""
import numpy as np
import itertools
import argparse

def integral(J,N0,N,R=4,Rperp=1):
    m=J-1
    cJ=2*J+6
    z0=2*np.pi*(np.arange(N0)+.5)/N0-np.pi
    z=2*np.pi*(np.arange(N)+.5)/N-np.pi
    agg=np.zeros(2)
    count=0
    def b(t):
        return np.sinc(t/(2*np.pi))**m
    for z0c in np.array_split(z0,max(1,N0//8)):
        q=np.stack(np.meshgrid(z0c,z,z,z,indexing='ij'),axis=-1).reshape(-1,4)
        v=np.zeros_like(q)
        vt={}
        for n in range(-R,R+1):
            t=q[:,0]+2*np.pi*n
            V=np.zeros_like(q)
            for lp in itertools.product(range(-Rperp,Rperp+1),repeat=3):
                k=q+2*np.pi*np.array([n,*lp])
                w=np.prod(b(k[:,1:])**2,axis=1)/np.sum(k*k,axis=1)
                V+=2*w[:,None]*k
            vt[n]=b(t)[:,None]*V
            v+=b(t)[:,None]*vt[n]
        vs=np.sum(v*v,axis=1)
        s=np.zeros(len(q))
        d1=np.zeros(len(q))
        for n,Vt in vt.items():
            t=q[:,0]+2*np.pi*n
            bv=b(t)
            a=np.sinc(cJ*t/(2*np.pi))
            ap=(cJ*t/2*np.cos(cJ*t/2)-np.sin(cJ*t/2))/(cJ*t*t/2)
            d=bv-a
            be=-d/(2*t)
            bp=-(t*ap+d)/(2*t*t)
            uv=np.sum((Vt-a[:,None]*v)*v,axis=1)/(4*t)
            s+=be*uv/(1+vs)
            d1+=be*bp*v[:,0]/(1+vs)
        agg+=np.array([s.sum(),d1.sum()])
        count+=len(q)
    single,derivative=agg/count
    return single, derivative, 4*single+derivative

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--J',type=int,default=6)
    p.add_argument('--Nmu',type=int,default=128)
    p.add_argument('--Nperp',type=int,default=12)
    p.add_argument('--R',type=int,default=4)
    p.add_argument('--Rperp',type=int,default=1)
    a=p.parse_args()
    assert a.Nmu%2==0 and a.Nperp%2==0, 'midpoint grid excludes t=0'
    s,d,total=integral(a.J,a.Nmu,a.Nperp,a.R,a.Rperp)
    print('EXPLORATORY ONLY',a)
    print('single',s,'derivative',d,'total',total)
