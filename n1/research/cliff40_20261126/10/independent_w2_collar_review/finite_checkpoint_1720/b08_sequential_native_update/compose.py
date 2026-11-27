from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
import numpy as np
import pivot as A
import neighbor as B
from gram import grams,positive,edge_audit,pt,add,up,neg,mul,sub
from interval import ad,enclosure,cp,cn,pf,independent_det
raw,native,aa,bb=map(Path,sys.argv[1:5])
for f,h in [(aa,"1b02b4fefd4779eb016af173aaf2b8bc1298b4dc81221319b7bd0a27121a7a52"),(bb,"eeb0042a207f7dea18cfd009a559e59f8cc2028cc74d9f4799aac09fa0fff402")]:assert hashlib.sha256(f.read_bytes()).hexdigest()==h
original=A.pins(raw,native)
sys.path.insert(0,str(native.resolve()))
from wilson_gauge import geometry
from ward_sample import shifts,PROJECTORS as P
geo=geometry(6)
def dy(q):return tuple(F(float(x)) for x in q)
def K(q1,q0):
 a=ad(q1);b=ad(q0);m=[[b[i][j]-a[i][j] for j in range(3)] for i in range(3)]
 K=[[F(0) for j in range(12)] for i in range(12)]
 for s in range(2):
  for i in range(3):
   for j in range(3):x=3*s+i;y=6+3*s+j;K[x][y]=m[i][j];K[y][x]=-m[i][j]
 return K
q1=dy([0,1,0,0]); q2=dy([0,0,1,0])
K1=np.array(K(q1,dy(original[0,2])),float)
ua,ba=A.input_u(); ub,rb=B.input_u()
ua=ua.reshape(A.DIM,12);ub=ub.reshape(A.DIM,12)
Xa=np.load(aa,allow_pickle=False).reshape(A.DIM,12); Xb=np.load(bb,allow_pickle=False).reshape(A.DIM,12)
mm=lambda a,b:np.einsum("ik,kj->ij",a,b,optimize=False)
Z1=mm(ua.T,Xa); cross=mm(ua.T,Xb)
Xcc=Xb-mm(Xa,np.linalg.solve(np.eye(12)+mm(K1,Z1),mm(K1,cross)))
updated=original.copy();updated[0,2]=list(map(float,q1))
Wr,R=shifts(updated/np.sqrt(np.einsum("...i,...i->...",updated,updated,optimize=False))[...,None],geo)
g=F(1)
assert positive(grams(updated,(0,1,2,3)),g)[0]
floor=g/(8*edge_audit((0,1,2,3)))+F(A.MASS)
assert floor>0
subfloor=np.nextafter(float(floor),-np.inf)
pre,stale_lower=A.verify(updated,Xb.reshape(A.V,4,3,12),rb,P,geo,Wr)
res,_=A.verify(updated,Xcc.reshape(A.V,4,3,12),rb,P,geo,Wr)
assert max(stale_lower)>1e-4 and max(res)<1e-9
e=up(res/subfloor)
Z=[[cp(0) for i in range(12)] for j in range(12)]
tops=[]
for i in range(12):
 for j in range(i+1,12):
  a=b=pt(0)
  for k in np.flatnonzero(ub[:,i]):
   val=ub[k,i];xx=Xcc[k,j]
   a=add(a,sub(mul(pt(val.real),pt(xx.real)),mul(pt(val.imag),pt(xx.imag))))
   b=add(b,add(mul(pt(val.real),pt(xx.imag)),mul(pt(val.imag),pt(xx.real))))
  radius=up(4*e[j]);Z[i][j]=add(a,(-radius,radius)),add(b,(-radius,radius))
  Z[j][i]=cn(Z[i][j]);tops.append(sum(max(abs(F(float(x))) for x in h)**2 for h in Z[i][j]))
assert 2*sum(tops)<F(1,10)**2
K2=K(q2,dy(updated[6,3]))
M=[[cp(0) for i in range(24)] for j in range(24)]
for j in range(12):
 M[j][:12]=Z[j][:];M[j][j+12]=cp(1);M[j+12][j]=cp(-1)
 for i in range(12):M[j+12][i+12]=enclosure(K2[j][i]),pt(0.)
d=independent_det(M,Z)
r,sw,p=pf(M)
assert r[0][0]>0 and r[1][0]<=0<=r[1][1] and d[0][0]>0
sq=mul(r[0],r[0]); assert d[0][0]<=sq[1] and sq[0]<=d[0][1]
print(json.dumps(dict(seed=810011,mass_exact=str(F(A.MASS)),neighbor_links=[[0,6,2],[6,7,3]],modified_W_floor=str(floor-F(A.MASS)),post_A_D_inverse_floor=str(floor),stale_residual_component_lower=float(max(stale_lower)),composed_residual_norm_upper=float(max(res)),composed_X_error_upper=float(max(e)),Z_next_frob_upper="1/10",first_and_second_pivot_orientation="positive by same-field accretivity",second_ratio=[float(t) for t in r[0]],second_det=[float(t) for t in d[0]],all_second_link_ratios_positive=True,native_chain=False),sort_keys=True))
