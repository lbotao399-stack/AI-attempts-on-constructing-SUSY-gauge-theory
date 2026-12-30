"""Root independent all-component finite AP Hessian Ward contractions; no continuum or interacting claim."""
import itertools as it
import numpy as np
from check_overlap_q_hessian import ordered
from math import pi
k=np.array(list(it.product(*[2*pi*(np.arange(4)+.5)/4]*4)))
def H(p,q):
    return np.array([[np.mean(ordered(k,p,q,m,n)+ordered(k,q,p,n,m)) for n in range(4)] for m in range(4)])
# Same-link second derivative spin trace is zero in literal q density; independently evaluate ordered matrices for all directions.
seeds=[((1,1,0,0),(0,1,1,0)),((1,2,1,0),(0,1,1,1)),((2,1,0,1),(1,0,1,1)),((0,1,1,1),(1,1,1,0)),((1,0,0,0),(0,0,1,0))]
max_res=0
for a,b in seeds:
    p=np.array(a)*pi/2;q=np.array(b)*pi/2
    h=H(p,q);hT=H(q,p).T
    res=[np.max(np.abs(h-hT)),np.max(np.abs((2j*np.sin(p/2))@h)),np.max(np.abs(h@(2j*np.sin(q/2)))),np.max(np.abs(H(p,-p)))]
    assert max(res)<2e-13, (a,b,res)
    max_res=max(max_res,*res)
    print(a,b,'max entry',np.max(np.abs(h)), 'max residual',max(res))
assert max(np.max(np.abs(H(np.array(a)*pi/2,np.array(b)*pi/2))) for a,b in seeds)>1e-4
print('PASS all components; maximum residual',max_res)
