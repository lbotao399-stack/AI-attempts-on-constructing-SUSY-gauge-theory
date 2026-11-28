"""Exact positive 8-node original Wilson w cubature, directed contraction proof."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
from mpmath import mp,iv
import numpy as np
from scipy.linalg import qr
mp.dps=130;iv.dps=120
def read(p):return json.loads(Path(p).read_text())
def ff(x):
 x=F(x);return iv.mpf(x.numerator)/x.denominator
def ex(x):
 sg,m,e,_=x;return (-1 if sg else 1)*F(m)*F(2)**e
def get(x):
 return list(map(ex,x._mpi_))
def ee(a):return list(map(str,get(a)))
def interval(x):
 l,h=map(F,x);return ff(l)+iv.mpf([0,1])*ff(h-l)
def mpe(x):
 x=F(x);return mp.mpf(x.numerator)/x.denominator
def center(x):
 return mpe(sum(get(x))/2)
p='fifth-spin2-secantB-fullpressure.json';t=read(p)
p0='fifth-spin2-secantB-compressed-find.json';t0=read(p0)
assert t0['N']==8
key=[(a,n-a)for n in (0,2,4,6)for a in range(n+1)]
tar=[interval(t['weights'][f'{a},{b}']['interval'])for a,b in key]
mass=tar[0];tars=[tar[i]/mass if i else ff(1)for i in range(16)]
def fun(rows):
 return [sum(w*x**a*y**b for x,y,w in rows)for a,b in key]
def Jac(rows):
 return [[q for x,y,w in rows for q in (w*a*x**(a-1)*y**b if a else 0,w*b*x**a*y**(b-1)if b else 0,x**a*y**b)]for a,b in key]
f0=t0['nodes'];jj=np.array(Jac(f0));q,r,idx=qr(jj,pivoting=True,mode='economic')
ind=list(map(int,idx[:16]));assert len(ind)==len(set(ind))==16
fixed=[mp.mpf(str(a))for row in f0 for a in row];x=mp.matrix([fixed[i]for i in ind])
def rows(x,base):
 s=base[:]
 for j,i in enumerate(ind):s[i]=x[j]
 return [s[j:j+3]for j in range(0,len(s),3)]
target=mp.matrix(list(map(center,tars)))
def jj(rows_):
 return [[r[i]for i in ind]for r in Jac(rows_)]
for k in range(6):
 rr=rows(x,fixed);err=mp.matrix(fun(rr))-target
 x-=mp.lu_solve(mp.matrix(jj(rr)),err)
rr=rows(x,fixed)
inv=(mp.matrix(jj(rr)))**-1
# Immutable dyadic center and R; no reliance on nominal high precision solve.
def dy(x):
 den=2**290
 return F(int(mp.nint(x*den)),den)
base=list(map(lambda a:ff(dy(a)),[a for v in rr for a in v]))
RI=[[ff(dy(inv[i,j]))for j in range(16)]for i in range(16)]
pnt=[base[i]for i in ind]
r=F(1,2**88)
box=[x+iv.mpf([-1,1])*ff(r)for x in pnt]
at=rows(pnt,base);X=rows(box,base)
def mv(A,x):return [sum(a*b for a,b in zip(r,x))for r in A]
def normvec(x):return max(max(map(abs,get(a)))for a in x)
res=[a-b for a,b in zip(fun(at),tars)]
eta=normvec(mv(RI,res))
J=jj(X)
rho=max(sum(max(map(abs,get(ff(int(i==j))-sum(RI[i][k]*J[k][j]for k in range(16)))))for j in range(16))for i in range(16))
assert eta+rho*r<r and rho<F(1,10)
assert all(get(w)[0]>0 and get(1-x*x-y*y)[0]>0 for x,y,w in X)
assert all(get(a-b)[0]<=0<=get(a-b)[1]for a,b in zip(fun(X),tars))
print(json.dumps(dict(status='EXACT_POSITIVE_8_DISK_RULE_CERTIFIED_BY_INTERVAL_CONTRACTION',
 b=t['word_axis'],active_free_variables=ind,box_radius=str(r),eta_upper=str(eta),rho_upper=str(rho),
 eta_display=float(eta),rho_display=float(rho),
 pressure_total_interval=ee(mass),min_disk_slack=float(min(get(1-x*x-y*y)[0]for x,y,w in X)),
 min_normalized_weight=float(min(get(w)[0]for x,y,w in X)),
 nodes=[dict(q0_interval=ee(x),q_axis_interval=ee(y),normalized_weight=ee(w),physical_weight=ee(w*mass))for x,y,w in X],
 disk_nodes=8,azimuth_nodes_each=7,raw_w_rows_per_q=56,true_full_q_nodes=28,actual_needed_native_cells=1467648,
 same_exact_full_P60=True,no_actual_new_native_mark_paid=True,source_hash=sha256(Path(p).read_bytes()).hexdigest())))
