import argparse,hashlib,itertools,json
from pathlib import Path
from decimal import Decimal as F,getcontext
getcontext().prec=70
p=argparse.ArgumentParser()
for n in ("paired","marks","directed","seed"):p.add_argument("--"+n,required=True,type=Path)
a=p.parse_args()
PIN={'directed': 'c95c936b7c11b91dd4fabe9dec471a807334993f7315b15ff0df23ba73df11ae', 'marks': 'e5957a7a9819cf3fe3ccf3e60aca1fdd06f70daf5ca05bda99e92fac0fb81078', 'paired': '6f34b6f3dcb2aaf93716ae437cb7246afbdd1a0ac2c4e95fa0065452be83dea5', 'seed': 'f5c85fd2b3e32cf493f6e7d7f6992b924c4bc2249e93c38ac88e537de63adf92'}
def load(k,p):
 data=p.read_bytes()
 if hashlib.sha256(data).hexdigest()!=PIN[k]:raise ValueError(f'wrong {k} fixture SHA256')
 return json.loads(data,parse_float=F)
d,pair,k,seed=(load(k,getattr(a,k)) for k in ('marks','paired','directed','seed'))
assert seed["field_sha256"]=="f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d"
def wedge(c,t):return c[0]*t[1]-c[1]*t[0]
def poly_bounds(A,L,Q):
 z=[]
 assert A<0<min(Q)
 for l,q in itertools.product(L,Q):
  r=(-l+(l*l-4*A*q).sqrt())/(2*q)
  z.append(r/(1+r))
 return min(z),max(z)
rows=[]
box=[x["whole_interval"] for x in k["channels"]]
for i,(raw,fix) in enumerate(zip(d["8"],pair["8"])):
 z,*m=raw["mu"]; assert abs(z-fix["common_cadence_z"])<F("1e-12")
 c,t,s=[tuple(m[j:j+2][i]/z for i in (0,1)) for j in (0,2,4)]
 assert z>0
 g=[]
 for q in itertools.product(*box):
  c1,t1,s1=q[:2],q[2:4],q[4:6]
  g.append((wedge(c1,t)+wedge(c,t1),wedge(t1,s)+wedge(t,s1)))
 L=[(min(r),max(r)) for r in zip(*g)]
 dd=wedge(c,t)
 bb=wedge(t,s)
 wt=(seed["masses"][i]["log_abs_pf"]-seed["masses"][1]["log_abs_pf"]).exp()
 fin={}
 for name,old,oldB in (("pooled_first_moment",dd,bb),("fixed_disjoint_cross",fix["normalized_d"],fix["normalized_b"])):
  pp=poly_bounds(old,L[0],k["D"])
  eps=[u*z/(wt*(1-u)+u*z) for u in pp]
  # Global conservative bound: B coefficients all negative independent of epsilon.
  coeffB=[oldB,L[1][1],k["B"][1]]
  fin[name]=dict(old_D=old,cross_D=L[0],p_zero=pp,proposal_fraction=eps,old_B=oldB,cross_B=L[1],all_B_coefficients_negative=all(x<0 for x in coeffB))
 rows.append(dict(node=i,proposal_positive_weight=wt,empirical_mean_weight=z,models=fin))
print(json.dumps({"rows":rows},indent=2,default=lambda x:float(x)))

