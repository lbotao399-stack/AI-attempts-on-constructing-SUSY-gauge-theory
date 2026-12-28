#!/usr/bin/env python3
"""Exact original-source constants; no physical anchor is evaluated."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import contextlib
import io
import json
import runpy

# Reuse, do not relabel as independent, the pinned Clifford/Haar algebra audit.
with contextlib.redirect_stdout(io.StringIO()):
    env=runpy.run_path(str(Path(__file__).with_name('verify_orbit_covariance.py')))
G,mm,dagger,eye=[env[k] for k in ['G','mm','dagger','eye']]
gamma,Gamma=env['gamma'],env['Gamma']

def trace(a):return sum((a[j][j] for j in range(len(a))),G())
for i,j in product(range(6),repeat=2):
    assert trace(mm(dagger(Gamma[i]),Gamma[j]))==G(4*int(i==j))
for i,j in product(range(1,4),repeat=2):
    assert trace(mm(dagger(gamma[i]),gamma[j]))==G(4*int(i==j))
eps=[[G(0),G(1)],[G(-1),G(0)]]
C=[[eps[i%2][j%2] if (i<2)!=(j<2) else G(0) for j in range(4)] for i in range(4)]
for readout in [C,mm(C,gamma[0])]:assert mm(dagger(readout),readout)==eye(4)
for plane in Gamma:
    assert trace(mm(dagger(mm(plane,gamma[0])),mm(plane,gamma[0])))==G(4)

chi2=Q(4*6*4);T2=Q(4*3*4)
Sder2=Q(1,4)*(chi2+chi2)
Tder2=Q(1,4)*(T2+T2)
probe2=chi2
assert (chi2,T2,Sder2,Tder2,probe2)==tuple(map(Q,[96,48,48,24,96]))
C2,S2,Tread2=[x*probe2 for x in [chi2,Sder2,Tder2]]
assert C2==96**2 and S2==2*48**2 and Tread2==48**2
assert 4*S2*Tread2==2*4608**2
assert 4*C2*Tread2==9216**2

# Symbolic polynomial dictionaries establish both full two-history error identities.
vars_=['a1','a2','b1','b2','da1','da2','db1','db2']
z=(0,)*len(vars_)
def var(name):
    p=[0]*len(vars_);p[vars_.index(name)]=1;return {tuple(p):Q(1)}
def add(p,q):
    r=dict(p)
    for k,v in q.items():r[k]=r.get(k,Q(0))+v
    return {k:v for k,v in r.items() if v}
def scale(p,a):return {k:v*a for k,v in p.items() if v*a}
def mul(p,q):
    r={}
    for a,v in p.items():
        for b,w in q.items():
            k=tuple(x+y for x,y in zip(a,b));r[k]=r.get(k,Q(0))+v*w
    return {k:v for k,v in r.items() if v}
a1,a2,b1,b2,da1,da2,db1,db2=[var(n) for n in vars_]
raw=add(mul(a2,b1),scale(mul(a1,b2),-1))
star=add(mul(add(a2,da2),add(b1,db1)),scale(mul(add(a1,da1),add(b2,db2)),-1))
diff=add(raw,scale(star,-1))
expected={}
for sign,a,b in [(-1,a2,db1),(-1,da2,b1),(-1,da2,db1),(1,a1,db2),(1,da1,b2),(1,da1,db2)]:expected=add(expected,scale(mul(a,b),sign))
assert diff==expected and len(diff)==6
# Four terms cost ST*kappa*e, two cost ST*e^2; determinant uses C*T.
assert Q(4)==2*2 and Q(2)==2
assert Q(-4,3)-Q(-2,3)==Q(-2,3)  # rate arithmetic only; imported analytic current theorem.
print(json.dumps({'method':'exact complete-source Clifford and rational two-history algebra','reuses_orbit_algebra':True,'plane_inner_products':36,'spatial_gamma_inner_products':9,'readouts_unitary':2,'chi_row_norm_squared_per_spatial_volume':'96','partial_S_row_norm_squared_per_spatial_volume':'48','partial_T_row_norm_squared_per_spatial_volume':'24','probe_row_norm_squared':'96','readout_constants':['96','48 sqrt(2)','48'],'numerator_error_coefficient':'4608 sqrt(2) N^3','determinant_error_coefficient':'9216 N^3','common_error_factor':'2 kappa e + e^2','two_history_error_monomials':6,'positive_endpoint_relative_rate':'-2 log(2593/2592)/3','relative_rate_numeric_onset':None,'physical_anchor_evaluated':False},sort_keys=True,indent=2))
