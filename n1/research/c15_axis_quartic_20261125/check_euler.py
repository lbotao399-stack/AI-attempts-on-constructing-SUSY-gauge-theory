#!/usr/bin/env python3
"""Full 4D exact Euler residual check of the PR71 scalar lift.

All gauge links and every original plaquette/path are retained. This is
an independent stationarity check, not a scalar reduced Hessian check.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import importlib.util
import json
from pathlib import Path

source=Path(__file__).with_name('verify_axis_quartic.py')
if not source.exists():source=Path(__file__).with_name('input_verify_axis_quartic.py')
spec=importlib.util.spec_from_file_location('input_quartic',source)
original=importlib.util.module_from_spec(spec);spec.loader.exec_module(original)

def check(y,coarse_sizes):
    m=len(y); assert coarse_sizes[1]==m
    sizes=tuple(3*n for n in coarse_sizes)
    sites=list(product(*(range(n) for n in sizes)))
    coarse_sites=list(product(*(range(n) for n in coarse_sizes)))
    roots=[tuple(3*v for v in x) for x in coarse_sites]
    offsets=list(product(range(3),repeat=4))
    n=3*m
    H=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        H[i][i]+=54;H[i][(i-1)%n]-=27;H[i][(i+1)%n]-=27
        for k in range(3*(i//3),3*(i//3)+3):H[i][k]+=1
    f=original.solve(H,[y[i//3] for i in range(n)])
    mean=[sum(f[3*i:3*i+3])/3 for i in range(m)]
    def shift(x,mu,step=1):
        return tuple((v+(step if a==mu else 0))%sizes[a] for a,v in enumerate(x))
    def angle(x,mu):
        return (f[x[1]] if mu==2 else F(0))-mean[x[1]//3]+mean[shift(x,mu)[1]//3]
    def connector(root,r):
        pos=root;terms=[]
        for mu,count in enumerate(r):
            for _ in range(count):terms.append((pos,mu,1));pos=shift(pos,mu)
        return pos,terms
    gradient=defaultdict(F);q=F(0);fourth=F(0)
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1,4):
                terms=[(x,mu,1),(shift(x,mu),nu,1),(shift(x,nu),mu,-1),(x,nu,-1)]
                curl=sum(sign*angle(v,direction) for v,direction,sign in terms)
                q+=curl*curl/2;fourth-=curl**4/96
                for v,direction,sign in terms:gradient[v,direction]+=sign*curl
    block_residuals=[]
    for coarse,root in zip(coarse_sites,roots):
        for mu in range(4):
            target=shift(root,mu,3); row=defaultdict(F);individual=[]
            for r in offsets:
                pos,terms=connector(root,r)
                for _ in range(3):terms.append((pos,mu,1));pos=shift(pos,mu)
                end,reverse=connector(target,r);assert pos==end
                terms.extend((v,direction,-sign) for v,direction,sign in reverse)
                individual.append(sum(sign*angle(v,direction) for v,direction,sign in terms)-(y[coarse[1]] if mu==2 else 0))
                for v,direction,sign in terms:row[v,direction]+=F(sign,81)
            residual=sum(individual)/81
            block_residuals.append(residual)
            if mu!=2:assert residual==0
            q+=residual*residual/2;fourth+=original.kernel4(individual)
            for key,value in row.items():gradient[key]+=residual*value
    nonzero=[{'link':[list(x),mu],'value':str(v)} for (x,mu),v in gradient.items() if v]
    assert not nonzero,nonzero[:10]
    transverse=coarse_sizes[0]*coarse_sizes[2]*coarse_sizes[3]
    reference=original.response(y,False)
    assert q/transverse==F(reference['quadratic'])
    assert fourth/transverse==F(reference['actual_quartic'])
    return {'coarse_sizes':coarse_sizes,'fine_links_checked':4*len(sites),'plaquettes':6*len(sites),
            'path_products':4*81*len(coarse_sites),'nonzero_euler_residuals':len(nonzero),
            'quadratic_per_transverse_site':str(q/transverse),'quartic_per_transverse_site':str(fourth/transverse)}

if __name__=='__main__':
    results=[check([F(1),F(-1)],(1,2,1,1)),
             check([F(1),F(-1)],(1,2,2,1)),
             check([F(1),F(-1,2),F(-1,2)],(2,3,2,2))]
    print(json.dumps(results,indent=2))
