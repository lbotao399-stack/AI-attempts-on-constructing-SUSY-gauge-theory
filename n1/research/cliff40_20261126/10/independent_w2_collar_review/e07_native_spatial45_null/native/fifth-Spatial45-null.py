from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import json
P=Path('fifth-spatial8-moments.py')
assert sha256(P.read_bytes()).hexdigest()=='84d1d12d2506ffaf2510816f38139ea5c4d210c4799650d06599827474c65846'
T=P.read_text();exec(compile(T[:T.index('B=[list(map(F,v))')],str(P),'exec'),globals())
parents={
9:'14365df73d08095e47b76d8aac67d1c69ece838a4dab609aa4bc633d9b80f914',
12:'27f52f7885258fb56c04627cfbac0886fea83aa6802758d05d370a1a226c47c8',
16:'cdc5045001e6dd099fc5274294f66d100454b341f5c3713626c5c860e14f5f77'}
legacy=[]
for n,s in parents.items():
 d=read('fifth-positive-spatial%d.json'%n,s)
 assert F(d['h0_exact'])==x
 legacy += [tuple(F(v) for q in row for v in q[:2])for row in d['spatial_node_quaternions_exact']]
for f in S[1:]:
 i,j,k,l,_=map(lambda a:F(a,16),f['q_s_numerators_den16'])
 z,b=map(F,f['w_exact'][:2]);legacy.append((i,j,k,l,z,b))
deck=list(dict.fromkeys(legacy))
# (q0 power,q_axis power,s0 power,s_axis power,w0 power,w_axis power)
B=list(product((0,2),(0,),(0,2,4),(0,),(0,2,4),(0,)))
B+=list(product((0,),(2,),(0,2,4),(0,),(0,2,4),(0,)))
B+=list(product((0,2),(0,),(0,2),(2,),(0,2,4),(0,)))
B+=list(product((0,2),(0,),(0,2,4),(0,),(0,2),(2,)))
assert len(B)==51 and len(set(B))==51
def ev(f,p):
 v=p[0]*(1-p[0]*p[0])
 for k,x in zip(f,p):
  v*=x**k
 return v
Q=[[ev(f,p)for f in B]for p in deck]
R=[q.copy() for q in Q];idx=[];r=0
# Exact RREF on all current and legacy physical observation support.
for j in range(len(B)):
 nz=[i for i in range(r,len(R)) if R[i][j]]
 if not nz:continue
 i=max(nz,key=lambda i:abs(R[i][j]))
 R[i],R[r]=R[r],R[i];a=R[r][j];R[r]=[x/a for x in R[r]]
 for i in range(len(R)):
  if i!=r and R[i][j]:R[i]=[a-R[i][j]*b for a,b in zip(R[i],R[r])]
 idx.append(j);r+=1
M=[]
def pol(e,shift=0):
 out=[F(0)]*(e+1+shift);out[e+shift]=F(1);return tuple(out)
for a,A,b,Bs,c,C in B:
 pp=[F(0)]*(a+4);pp[a+1]=F(1);pp[a+3]=F(-1)
 axs=[A,Bs,C];j=axs.index(2) if 2 in axs else 0
 M.append(outer(tuple(pp),pol(b),pol(c),j,axs[j]))
best=None
for j in range(len(B)):
 if j in idx:continue
 v=[F(0)]*len(B);v[j]=F(1)
 for i,k in enumerate(idx):v[k]=-R[i][j]
 norm=sum(map(abs,v));v=[x/norm for x in v]
 assert sum(map(abs,v))==1
 assert all(sum(a*b for a,b in zip(row,v))==0 for row in Q)
 mm=sum((I(a)*b for a,b in zip(v,M)),I(0))
 if mm.h<0:
  mm=I(-mm.h,-mm.l);v=[-a for a in v]
 if best is None or mm.l>best[0].l:best=(mm,v)
cut,v=best
assert cut.l>0
# When lifted jointly, multiply scalar terms by (1-h0²)/(1-x²)
# and axis terms by one genuine (h_vec·g_vec)^2/(1-x²).
# Each term has h degree <=2, and remains centre-even; at ±I all vanish.
Rmom=moment(32,1,0)+I(-1)*moment(32,3,0)
actual=Rmom*cut
eps=F(1,2**8)
cert=actual*I(eps)
assert eps/(1-x*x)<F(36,1000)
assert cert.l>F(19,10**11)
assert F(3,10)*cert.l>F(5,10**11)
print(json.dumps(dict(status='EXACT_CUMULATIVE_45_SUPPORT_NATIVE_ENVELOPE_NULL_WITH_NONZERO_TRUE_WILSON_MOMENT',
 unique_exact_observed_coordinate_rows=len(deck),rank=r,envelope_dimension=len(B),nullspace_dimension=len(B)-r,
 mode_definitions=B,mode_coefficient_L1_one_exact=list(map(str,v)),
 conditional_full_wilson_moment_interval_exact=[str(cut.l),str(cut.h)],conditional_full_wilson_moment_interval_display=[float(cut.l),float(cut.h)],
 native_r_tilt_lift_interval_display=[float(actual.l),float(actual.h)],
 example_scaled_shift_2_neg8_display=[float(cert.l),float(cert.h)],
 one_node_angular_weighted_shift_lower='5e-11 if other node values held fixed; not a theorem of full h aggregate shift',
 qualification='not actual independently variable Wilson cofactor; information bound only, no new signed marks')))
