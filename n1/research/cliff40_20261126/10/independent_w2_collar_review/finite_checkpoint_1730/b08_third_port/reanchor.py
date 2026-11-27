from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
import numpy as np
import pivot as A
import neighbor as B
import third as C
from gram import grams,positive,edge_audit,pt,add,up,neg,mul,sub
from interval import ad,enclosure,cp,cn,pf,independent_det
raw,native,aa,bb,cc=map(Path,sys.argv[1:6])
for f,h in [(aa,"1b02b4fefd4779eb016af173aaf2b8bc1298b4dc81221319b7bd0a27121a7a52"),(bb,"eeb0042a207f7dea18cfd009a559e59f8cc2028cc74d9f4799aac09fa0fff402"),(cc,"2077352a27aa23570e199a8f048e179657eb4928b17ea74b6b86c460e9357db9")]:assert hashlib.sha256(f.read_bytes()).hexdigest()==h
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

def verify_on(q,X,b):
 wr,_=shifts(q/np.sqrt(np.einsum("...i,...i->...",q,q,optimize=False))[...,None],geo)
 return A.verify(q,X.reshape(A.V,4,3,12),b,P,geo,wr)
mm=lambda a,b:np.einsum("ik,kj->ij",a,b,optimize=False)
def lift(X,Xa,Ua,m):
 z=mm(Ua.T,Xa); cross=mm(Ua.T,X)
 g=np.linalg.solve(np.eye(12)+mm(m,z),mm(m,cross))
 return X-mm(Xa,g)
ua,b_a=A.input_u(); ub,b_b=B.input_u(); uc,b_c=C.input_u()
ua=ua.reshape(A.DIM,12);ub=ub.reshape(A.DIM,12);uc=uc.reshape(A.DIM,12)
X0,Y0,Z0=[np.load(f,allow_pickle=False).reshape(A.DIM,12) for f in (aa,bb,cc)]
qa=dy([0,1,0,0]); qb=dy([0,0,1,0]); qc=dy([0,0,0,1])
qa_m=np.array(K(qa,dy(original[0,2])),float)
Y1=lift(Y0,X0,ua,qa_m); Z1=lift(Z0,X0,ua,qa_m)
gauge_a=original.copy();gauge_a[0,2]=qa
e1,_=verify_on(gauge_a,Z1,b_c)
qb_m=np.array(K(qb,dy(original[6,3])),float)
gauge_b=gauge_a.copy();gauge_b[6,3]=qb
Z2=lift(Z1,Y1,ub,qb_m)
e_stale,stale_lower=verify_on(gauge_b,Z1,b_c)
e2,_=verify_on(gauge_b,Z2,b_c)
assert max(stale_lower)>1e-4 and max(e2)<1e-9
g=F(1); assert positive(grams(gauge_b,(0,1,2,3)),g)[0]
floor=g/(8*edge_audit((0,1,2,3)))+F(A.MASS)
assert floor>0
e=up(e2/np.nextafter(float(floor),-np.inf))
N=[[cp(0) for _ in range(12)] for _ in range(12)]; tops=[]
for i in range(12):
 for j in range(i+1,12):
  ar=ai=pt(0)
  for m in np.flatnonzero(uc[:,i]):
   x=uc[m,i];y=Z2[m,j]
   ar=add(ar,sub(mul(pt(x.real),pt(y.real)),mul(pt(x.imag),pt(y.imag))))
   ai=add(ai,add(mul(pt(x.real),pt(y.imag)),mul(pt(x.imag),pt(y.real))))
  r=up(4*e[j]);N[i][j]=add(ar,(-r,r)),add(ai,(-r,r));N[j][i]=cn(N[i][j])
  tops.append(sum(max(abs(F(float(x))) for x in v)**2 for v in N[i][j]))
assert 2*sum(tops)<F(1,10)**2
M=[[cp(0) for i in range(24)] for j in range(24)]
kc=K(qc,dy(gauge_b[7,1]))
for i in range(12):
 M[i][:12]=N[i][:];M[i][i+12]=cp(1);M[i+12][i]=cp(-1)
 for j in range(12):M[i+12][j+12]=enclosure(kc[i][j]),pt(0.)
d=independent_det(M,N); r,*_=pf(M); sq=mul(r[0],r[0])
assert r[0][0]>0 and r[1][0]<=0<=r[1][1] and d[0][0]>0 and d[0][0]<=sq[1] and sq[0]<=d[0][1]
print(json.dumps(dict(seed=810011,links=[[0,6,2],[6,7,3],[7,43,1]],after_A_res=float(max(e1)),after_B_stale_res_component=float(max(stale_lower)),after_B_reanchored_res=float(max(e2)),after_B_W_floor="1/192",after_B_solution_error=float(max(e)),C_Z_frob_upper="1/10",C_ratio=list(map(float,r[0])),C_det=list(map(float,d[0])),C_orientation="positive for all unit candidates",no_full_factors_after_archive_base=True,physical_samples=False),sort_keys=True))
