"""Outward binary64 proof of the two-projection point-split Ward test on 32^4."""
from itertools import combinations_with_replacement
from math import isqrt
from fractions import Fraction
from pathlib import Path
from runpy import run_path

import numpy as np

ward = run_path(str(Path(__file__).with_name('ward_matrix.py')))
MAGNETIC, PLANES, mult, trace_tensor = (ward[name] for name in ('MAGNETIC', 'PLANES', 'mult', 'trace_tensor'))


class Box:
    __array_priority__ = 1000

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    def __add__(self, b):
        b = box(b)
        return Box(np.nextafter(self.lo+b.lo, -np.inf), np.nextafter(self.hi+b.hi, np.inf))

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self,b):
        return self+-box(b)

    def __rsub__(self,b):
        return box(b)+-self

    def __mul__(self,b):
        b = box(b)
        candidates = np.broadcast_arrays(self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(np.nextafter(np.minimum.reduce(candidates),-np.inf),
                   np.nextafter(np.maximum.reduce(candidates),np.inf))

    __rmul__ = __mul__

    def __truediv__(self,b):
        b = box(b)
        assert np.all((b.lo>0)|(b.hi<0))
        return self*Box(np.nextafter(1/b.hi,-np.inf),np.nextafter(1/b.lo,np.inf))

    def __getitem__(self,i):
        return Box(self.lo[i],self.hi[i])

    def __str__(self):
        return f'[{float(self.lo):.15g}, {float(self.hi):.15g}]'


def box(a):
    return a if isinstance(a,Box) else Box(a)


def add_axis(a):
    # Exact binary-tree summation of intervals along the final axis.
    while a.lo.shape[-1]>1:
        n=a.lo.shape[-1]
        if n%2:
            padshape=a.lo.shape[:-1]+(1,)
            a=Box(np.concatenate((a.lo,np.zeros(padshape)),axis=-1),
                  np.concatenate((a.hi,np.zeros(padshape)),axis=-1))
        a=a[...,0::2]+a[...,1::2]
    return a[...,0]


def cos_table():
    # At scale 2^160, iterate cos(x/2)=sqrt((1+cos(x))/2).
    unit=1<<160
    ca,cb=0,0
    for _ in range(4):
        ca=isqrt((unit+ca)*unit//2)
        cb=isqrt(((unit+cb)*unit+1)//2)+1
    # T_j recurrence at cos(pi/32) uses signed interval products.
    tab=[(unit,unit),(ca,cb)]
    for j in range(2,17):
        old,now=tab[-2:]
        choices=[a*b for a in now for b in (ca,cb)]
        tab.append((2*min(choices)//unit-old[1], -((-2*max(choices))//unit)-old[0]))
    tab[16]=(0,0)
    table=[]
    for j in range(64):
        n=min(j,64-j)
        a,b=tab[n] if n<=16 else (-tab[32-n][1],-tab[32-n][0])
        if a==b and a in (-unit,0,unit): table.append((a/unit,b/unit))
        else: table.append((np.nextafter(a/unit,-np.inf),np.nextafter(b/unit,np.inf)))
    return Box(*np.array(table).T)


def coefficients():
    n,t,order=32,15,7
    ct=cos_table()
    cos=lambda v: ct[np.asarray(v)%64]
    sin=lambda v: ct[(16-np.asarray(v))%64]
    coords=np.array(list(combinations_with_replacement(range(17),3)),dtype=int)
    counts=Box(np.array([mult(row,n) for row in coords])); assert int(counts.lo.sum())==n**3
    q0=2*np.arange(n)[None,:]
    k0=q0+1
    q=[q0]+[2*coords[:,[i]] for i in range(3)]
    h=[2*sin(v//2) for v in q]
    c=[cos(v//2) for v in q]
    norm=sum(v*v for v in h)
    norm.lo[0,0]=norm.hi[0,0]=1
    gauge={}
    for p,(a,b) in enumerate(PLANES):
        for j,(u,v) in enumerate(MAGNETIC):
            if not {a,b}.intersection((u,v)): continue
            z=Box(0)
            if b==v: z=z+h[a]*h[u]
            if b==u: z=z-h[a]*h[v]
            if a==v: z=z-h[b]*h[u]
            if a==u: z=z+h[b]*h[v]
            mat=z*c[a]*c[b]*c[u]*c[v]/norm
            atzero=Box(int((a,b)==(u,v)))/3
            mat.lo[0,0],mat.hi[0,0]=atzero.lo,atzero.hi
            electric=a==0
            ga=(sin(t*q0),cos(t*q0)*sin(q0)) if electric else (cos(t*q0),-sin(t*q0)*sin(q0))
            gauge[p,j]=[add_axis(mat*x)/n for x in ga]
    spin=trace_tensor()
    mixing={}
    for op,proj,v,der in np.ndindex(3,2,5,2):
        total=Box(0)
        for p,j in gauge:
            sign=spin[op,proj,v,p,j]
            if sign:
                imaginary_gauge=PLANES[p][0]==0
                imaginary_fermion=v>=2
                assert imaginary_gauge == imaginary_fermion
                total+=int(sign)*(-1 if imaginary_gauge else 1)*gauge[p,j][der]
        mixing[op,proj,v,der]=(counts/n**3)*total
    W=1-cos(k0)+sum(1-cos(v) for v in q[1:])
    sins=[sin(v) for v in q[1:]]
    sk=sin(k0)
    D=W*W+sk*sk+sum(v*v for v in sins)
    assert D.lo.min()>0.09**2
    unit=Box(1)/2592
    u=Box(1)/D
    previous=Box(0)
    vals=[]
    for degree in range(order+1):
        real=W*u+unit*previous
        base=add_axis(cos(t*k0)*u)/n
        vector0=add_axis(sin(t*k0)*sk*u)/n
        K0=[add_axis(cos(t*k0)*real)/n,vector0]+[s[:,0]*base for s in sins]
        K1=[-add_axis(sin(t*k0)*sk*real)/n,add_axis(cos(t*k0)*sk*sk*u)/n]+[-s[:,0]*vector0 for s in sins]
        projected={}
        for op,proj in np.ndindex(3,2):
            total=sum(mixing[op,proj,v,0]*(K0 if op==2 else K1)[v] for v in range(5))
            if op<2: total+=sum(mixing[op,proj,v,1]*K0[v] for v in range(5))
            projected[op,proj]=add_axis(total)
        vals.append(projected)
        previous,u=u,-(2*W*unit*u+unit*unit*previous)/D
    return vals


def run():
    coeff=coefficients()
    u=Fraction(100,9*2592)
    assert 36*Fraction(100,9)*u**8/(1-u) < Fraction(1,10**14)
    assert 36*Fraction(100,9)**2*8*u**7/(1-u)**2 < Fraction(1,10**10)
    tol=Box(-1e-14,1e-14)
    dtol=Box(-1e-10,1e-10)
    def evaluate(key,x,derivative=False):
        value=Box(0)
        if derivative:
            for j in range(len(coeff)-1,0,-1): value=value*x+j*coeff[j][key]
            return 2592*value+dtol
        for part in reversed(coeff): value=value*x+part[key]
        return value+tol
    interval=Box(-1,1)
    for name,k in [('T scalar',(1,0)),('chi temporal',(2,1)),('S temporal slope',(0,1))]:
        v=evaluate(k,interval,name.endswith('slope'))
        print(name,str(v))
        if name=='T scalar': assert v.hi < -1e-8
        else: assert v.lo > 6e-7
    for denom,sgn in [(5800,-1),(6000,1)]:
        val=evaluate((0,1),Box(-2592)/denom)
        print('S temporal at -1/'+str(denom),str(val))
        assert val.hi < 0 if sgn<0 else val.lo > 0
    sm=evaluate((0,1),Box(0))/evaluate((2,1),Box(0))
    print('Projected mass at bare zero',str(sm))
    assert sm.lo>0.00016 and sm.hi<0.00018

if __name__=='__main__': run()
