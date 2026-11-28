import sys;sys.set_int_max_str_digits(100000)
from pathlib import Path
from math import factorial as f,comb
from fractions import Fraction as Q
from functools import lru_cache
import json,contextlib,io
s=Path('ifa34-b130-full-z/solve.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s[:s.index('# Represent')])
RR={f:(set(T),m)for f,T,m in g['groups']['B']}
B0=set(P['previous'])|set(P['additions'])|set(own)
B1=set(RR)-B0
V=lambda F:set().union(*(RR[f][0]for f in F))
assert len(B0)==22 and len(B1)==848 and V(B0)&V(B1)=={v}
vf={a for a in RR if v in RR[a][0]}
assert len(vf)==8 and not any(RR[a][1]for a in vf)
H=vf&B0
assert H=={('even',(5,7,3,3))} and RR[next(iter(H))][0]=={z,v}
newv=V(vf)-{v,z}
assert newv=={(4,7,4,2),(4,7,4,4),(5,8,5,3)}
bc={q:(1,0,0,0)for q in newv}
for typ,t in vf-H:
 if typ=='even':
  assert all(co(t,a)==(1,0)for a in nb(t))
  assert t not in {p[1] for p in B0}
 else:assert co(*t)==(1,0)
assert sum(t=='even'for t,y in vf-H)==4
w=(5,8,5,3)
wf={a for a in RR if w in RR[a][0]}
assert len(wf)==8 and not any(RR[a][1] for a in wf)
WH=wf&vf
assert WH=={('even',(5,8,4,3))} and RR[next(iter(WH))][0]=={v,w}
assert len([x for x in wf-WH if x[0]=='even'])==5
assert all(all(co(x[1],a)==(1,0)for a in nb(x[1])) if x[0]=='even' else co(*x[1])==(1,0)for x in wf)
pins=V(wf|vf)-{w,v,z}
assert pins=={(4,7,4,2),(4,7,4,4),(5,8,7,3),(5,7,6,3)}
# Four even and three bare non-shared v weights all radial for these true exterior controls.
# Finite Taylor supplies exact rational polynomial in u=z0, plus raw thermal dual.
def plus(a,b):
 c=[Q(0)]*max(len(a),len(b))
 for p in (a,b):
  for i,v in enumerate(p):c[i]+=v
 return c
def sc(a,c):return [x*c for x in a]
def conv(a,b):
 c=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def dual(a,b):
 return conv(a[0],b[0]),plus(conv(a[1],b[0]),conv(a[0],b[1]))
coef=lambda n:Q(1,4**n*f(n)*f(n+1))
def poly(a,n,coeff,k):
 S=[Q(0)];D=[Q(0)];P=[Q(1)]
 for i in range(n+1):
  c=coeff(i);S=plus(S,sc(P,c)); D=plus(D,sc(P,c*i*k));P=conv(P,a)
 return S,D
def apply(J):
 # Arc moments Ξ(a,h)=E[t^a(1-t²)^h] under Haar v0.
 @lru_cache(None)
 def mu(a):
  if a%2:return Q(0)
  if a==0:return Q(1)
  return Q(a-1,a+2)*mu(a-2)
 @lru_cache(None)
 def xi(a,h):return sum((-1)**i*comb(h,i)*mu(a+2*i)for i in range(h+1))
 @lru_cache(None)
 def fxi(a,h):
  return tuple(sum(c*xi(i+a,h)for i,c in enumerate(p)) for p in J)
 CP=[[Q(1)]];DP=[[Q(1)]];HP=[[Q(1)]]
 for _ in range(28):
  CP.append(conv(CP[-1],[38,12]));DP.append(conv(DP[-1],[12,2]));HP.append(conv(HP[-1],[4,0,-4]))
 Z=[Q(0)];K=[Q(0)]
 for n in range(29):
  for h in range(n//2+1):
   for a in range(n-2*h+1):
    b=n-2*h-a
    c=coef(n)*Q(f(n),f(2*h)*f(a)*f(b)*(2*h+1))
    Z0,K0=fxi(a,h)
    pp=conv(conv(CP[b],DP[a]),HP[h])
    Z=plus(Z,sc(pp,c*Z0));K=plus(K,sc(pp,c*(K0+2*n*Z0)))
 # Each block tail nonnegative G, exp can alternate. Bound exact uniform output absolute at k=1.
 Ftail=2*coef(29)*64**29; Ktail=58*Ftail
 Etail=2*Q(3**41,f(41)); Ektail=41*Etail
 return Z,K
Y=poly([0,2],40,lambda n:Q(1,f(n)),1)
for _ in range(5):Y=dual(Y,poly([50,14],28,coef,2))
W=apply(Y)
J=poly([0,3],40,lambda n:Q(1,f(n)),1)
for _ in range(3):J=dual(J,poly([50,14],28,coef,2))
Z,K=apply(dual(J,W))
# Absolute weight/thermal envelopes e^8<3000, e^3<21, heat per term <=43 for remainder products.
# Compose source-free directed value/thermal errors in two stages.
Ftail=2*coef(29)*64**29; Ktail=58*Ftail
Etail=2*Q(3**41,f(41)); Ektail=41*Etail

errW=(6*(Ftail+Ktail)*3000**5*8+(Etail+Ektail)*3000**6)*52
ampW=max(sum(map(abs,L))for L in W)
errJ=(3*(Ftail+Ktail)*3000**2*21+(Etail+Ektail)*3000**3)*28
ampJ=3000**3*21*28
errInside=2*(errW*ampJ+errJ*ampW+errW*errJ)
res=2*errInside*3000*9+(Ftail+Ktail)*2*(ampW*ampJ+errInside)
def ev(L,u):return sum(c*u**i for i,c in enumerate(L))
samples=[]
for u in [-1,Q(-3,5),0,Q(3,5),1]:
 x,y=ev(Z,u),ev(K,u)
 assert x-res>0
 samples.append(dict(u=str(u),value=[float(x-res),float(x+res)],thermal=[float(y-res),float(y+res)]))
assert samples[-1]['value'][0]>samples[0]['value'][1]
rest=B1-((vf-H)|(wf-WH))
print(json.dumps(dict(sep=[list(v)],B_remaining=len(B1),B_after_move=len(rest),unpaid_source_marks=sum(RR[t][1]for t in rest),next_frontier=sorted(V(rest)&V(B0|vf|wf)),transfer=dict(Z=list(map(str,Z)),K=list(map(str,K)),uniform_abs_tail=str(res),samples=samples),conditions={'v_fully_haar':v,'source_free':True,'outside_identity':sorted(pins),'raw_joint_v_scale':'none; normalized Haar v'},new_factors=sorted((vf-H)|(wf-WH)),full_haar_w=w,unowned_new_frontier=sorted(pins),shared=sorted(H)),indent=2))
