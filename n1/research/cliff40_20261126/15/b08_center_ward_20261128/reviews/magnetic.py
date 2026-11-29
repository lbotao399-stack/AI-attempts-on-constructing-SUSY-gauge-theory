"""Exact quadrature for an elementary magnetic tube with the four-edge kernel."""
from fractions import Fraction
from itertools import product
import numpy as np
import json

# Uniform Q8 reproduces the normalized SU2 Haar first and quadratic coordinate moments.
group=np.concatenate((np.eye(4,dtype=int),-np.eye(4,dtype=int)))
assert np.array_equal(group.T @ group,2*np.eye(4,dtype=int))
assert np.all(group.sum(axis=0)==0)
def mul(p,q):
    a,b,c,d=map(int,p); e,f,g,h=map(int,q)
    return [a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e]
def flip(q):
    return [q[0],-q[1],-q[2],-q[3]]
f=np.empty((8,8,8,8,3),dtype=int)
for i,j,k,l in product(range(8),repeat=4):
    f[i,j,k,l]=mul(mul(group[i],group[j]),mul(flip(group[k]),flip(group[l])))[1:]
# f is twice the original leaf color. Wilson traces are exactly quaternion scalar products.
kin=group @ group.T
v=f.copy()
rows=[]
for length in range(1,5):
    for axis in range(4):
        v=np.moveaxis(np.tensordot(kin,v,axes=(1,axis)),0,axis)
    dot=int(np.sum(v*f,dtype=np.int64))
    exact=Fraction(12*dot,4*8**(4*(length+1)))
    assert exact==Fraction(9,4*4**(4*length))
    rows.append((length,str(exact)))
print(json.dumps(dict(states=8**4,measure='Q8 Haar degree-two quadrature per link',coefficient=rows)))
