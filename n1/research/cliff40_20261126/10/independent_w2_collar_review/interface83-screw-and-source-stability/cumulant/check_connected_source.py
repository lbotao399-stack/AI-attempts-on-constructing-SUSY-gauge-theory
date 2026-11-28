from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from subprocess import run
from itertools import combinations
import json,sys,numpy as np
root=Path(__file__).resolve().parent
pins={'legacy/ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d','legacy/wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','legacy/hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013','beta8_signed_ward_transfer/README.md':'778e1e9e300963bed6a29f57d2c4495db3fa813e6e361a5cd97a5a293d0f2843','beta8_signed_ward_transfer/receipt.json':'404b17ecb009c4f580b11c0fad53b98099077000169384537e2fe58a402e1bd5','beta8_signed_ward_transfer/check.py':'c009ee33f59b9998b59d05c6c27dc7ce2fff4fc72b63bd2924123081b0c99f1b'}
for p,h in pins.items(): assert sha256((root/p).read_bytes()).hexdigest()==h,p
b=json.loads((root/'beta8_signed_ward_transfer/receipt.json').read_text())
assert b==json.loads(run([sys.executable,'-W','error','-B',str(root/'beta8_signed_ward_transfer/check.py')],check=True,capture_output=True,text=True).stdout)
sys.path.insert(0,str(root/'legacy'))
from ward_sample import GAMMA,BIVECTOR,shifts
from wilson_gauge import PLANES,geometry,curvature
N=6;V=N**4;d=12*V;eta=F(1,41472);rho=F(1,10**7)
assert F(b['mass_abs_cap'])==eta and F(b['rho'])==rho
assert (b['verified_Haar_negative_support_upper'],b['verified_Haar_enlarged_bad_upper'],b['negative_vacuum_over_Pplus_upper'])==('10^-14777','10^-14770','10^-494')
ep=np.array([[0,1],[-1,0]]);o=np.zeros((2,2),dtype=int);C=np.block([[o,ep],[ep,o]]);I=np.eye(4)
assert np.array_equal(C.T,-C) and np.array_equal(C@C,-I)
for i,g in enumerate(GAMMA):
 assert np.array_equal(g.T@C,-C@g)
 for j,h in enumerate(GAMMA): assert np.array_equal(g@h+h@g,2*I*(i==j))
ids=[i for i,(a,c) in enumerate(PLANES) if a>0]
assert [PLANES[i] for i in ids]==list(combinations(range(1,4),2)) and np.max(np.abs(BIVECTOR[ids]))==1
geo=geometry(N);u=np.zeros((V,4,4));u[:,:,0]=1
curv,act=curvature(u,geo);assert act==0 and not np.any(curv)
_,links=shifts(u,geo)
for i,t in enumerate(geo[0]): assert np.array_equal(links[0,i],(-1 if t[0]==N-1 else 1)*np.eye(3))
def pf(a):
 if not len(a): return 1
 return sum((-1)**(j+1)*int(a[0,j])*pf(a[np.ix_(inds,inds)]) for j in np.nonzero(a[0])[0] for inds in [[i for i in range(1,len(a)) if i!=j]])
assert pf(np.kron(C,np.eye(3,dtype=int)))**V==1
marks=tuple((i,0,0,0) for i in range(4));assert len(set(marks))==4
L=12*3*4*F(1,2);assert L==72
assert ((4+eta)**2+4)**(d//4)<10**5059
r=F(1,10**(14777-5059-9224));bad=F(1,10**(14770-5059-9224))
def B(k):return L**(2*k)*(rho**(-k)+bad)
def E(k):return 4*r*(L**(2*k)+B(k))
c=E(2)+3*(2*B(1)*E(1)+E(1)**2)
assert c<F(1,10**471)
print(json.dumps(dict(N=N,beta=8,AP=True,eta=str(eta),marks=marks,spin_row=0,L=int(L),scaled_1e472=float(c*10**472),strict_power=471)))
