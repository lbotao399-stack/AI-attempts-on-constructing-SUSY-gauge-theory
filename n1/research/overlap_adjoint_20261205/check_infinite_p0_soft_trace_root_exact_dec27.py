"""Exact rational six interval ratios and endpoint aggregation."""
import numpy as np,itertools as it
from fractions import Fraction as F
from pathlib import Path
P=Path(__file__).resolve().parent
d=np.load(P/'cert_q_scalar_clifford_p0000_bounds_dec27.npz');lmap={tuple(map(int,r)):i for i,r in enumerate(d['aliases'])}
g=np.load(P/'cert_graph_nonlong_p0000_bounds_dec27.npz')['rows']
def ran(a):return [F(float(x))for x in a]
def divide(a,b):
 assert not (b[0]<=0<=b[1]);q=[x/y for x,y in it.product(a,b)];return [min(q),max(q)]
def mult(a,b):
 q=[x*y for x,y in it.product(a,b)];return [min(q),max(q)]
lo=hi=F(0);n=0
for j,k in it.product(range(2),range(1,4)):
 l=[0]*4;l[1]=j
 for z in [0,2,3][:k]:l[z]=1
 l=tuple(l);r=next(r for r in g if tuple(map(int,r[:4]))==l)
 qinf=ran(np.load(P/f'cert_q_infinite_p0_N48_{j}{k}_bounds_dec27.npz')['rows'][0,-2:])
 qf=ran(d['Q'][lmap[l],2,3]);tf=ran(r[-2:]);ratio=divide(tf,qf)
 assert ratio[0]>0 and qinf[1]<0
 tr=mult(ratio,qinf);w=int(r[4]);lo+=w*tr[0];hi+=w*tr[1];n+=w
assert n==78 and F('-0.015484284031252463')<=lo<=hi<=F('-0.015145264290887169')
print("PASS exact six positive ratios, all six infinite scalar intervals negative, 78 aliases; trace",float(lo),float(hi))
