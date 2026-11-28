from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
s=Path('e07_kl_wide_x_macro_q8_global_mass_gate.py').read_text()
src=s[:s.index("x0=data(P)")]
# Calculate physical real D transport at actual full target, then
# analytically redo same free-kernel bound in a complex disk.
Uphys=F(1,41472)
exec(src.replace("U=F('1e-8')","U=F(1,41472)"))
logD=Lfull
obs=F('0.25')
# Exact same operator-norm formulas also hold for |z|<=obs with
# free z from resolvent and Wilson gamma5 bound at conjugate z.
DD=1-2*obs; jfree=2/DD
ls,lp,lo=(F(z)/DD for z in ('.344','.339','.295'))
cs=F('.31')+obs*F('.118')/DD
cp=F('.038')+obs*F('.344')*lp
co=F('.073')+obs*F('.344')*lo
def complex_bound(E):
 bs=E/(1-cs*E);assert cs*E<1
 js=jfree+ls*ls*bs
 bw=dr/(1-js*dr);assert js*dr<1
 return bs,js,bw
# No zero of relative Pf on disk, even actual full-angle E<=2.
complex_bound(F(2))
E=F('1.06');bs,js,bw=complex_bound(E)
ps0=lp+ls*bs*cp; os0=lo+ls*bs*co
jp=ps0/(1-js*dr);jo=os0/(1-js*dr)
jplocal=F('.296')+obs*F('.1148')/DD+bs*cp*cp+bw*ps0*ps0
Pf=(1+cs*E)**8*(1+js*dr)**12
# Absolute bound AFTER exact p-even pairing and before Cauchy:
# |(Pg)_t| <= Pmax*((8*p-local)*C*Groot+2*C*Gp*Groot)*sin² p.
M=Pf*(8*jplocal*C*jo+2*C*jp*jo)*ps*(1+Q)
print('physical p-even complex disk radius & M',float(obs),float(M),'true real full Dirac condition',float(Jfull),float(logD))
assert M<F('.001')
P=Path('e07_kl_wide_x_macro_q8_global_polar_0_join.json')
paths=[Path(f'e07_kl_wide_x_macro_q8_global_polar_{k}_join.json')for k in (-1,1,2)]
a=[];N0=iv(data(P)['N']);h=F('1e-8')
for u,f in zip((-1,1,2),paths):
 z=data(f);assert F(z['mass'])==u*h and z['fresh_atoms']==166464
 a.append(iv(z['N']))
V=[a[0],N0,a[1],a[2]]
tt=[-1,0,1,2]
def plus(A,B):return (A[0]+B[0], A[1]+B[1])
def scale(A,c):return (min(c*A[0],c*A[1]),max(c*A[0],c*A[1]))
def sm(A):return (sum(a[0]for a in A),sum(a[1]for a in A))
C=[]
for i,t in enumerate(tt):
 q=[F(1)]
 for j,u in enumerate(tt):
  if i==j:continue
  v=[F(0)]*(len(q)+1)
  for k,b in enumerate(q):v[k]-=b*u/(t-u);v[k+1]+=b/(t-u)
  q=v
 C.append(q)
coef=[sm([scale(V[i],C[i][k])for i in range(4)])for k in range(4)]
assert coef[0]==N0
# Independent Newton coefficient check in signed node units.
f01=scale(plus(V[1],scale(V[0],-1)),F(1))
f12=scale(plus(V[2],scale(V[1],-1)),F(1))
f23=scale(plus(V[3],scale(V[2],-1)),F(1))
f012=scale(plus(f12,scale(f01,-1)),F(1,2))
f123=scale(plus(f23,scale(f12,-1)),F(1,2))
f0123=scale(plus(f123,scale(f012,-1)),F(1,3))
check=[N0,sm([f01,f012,scale(f0123,-1)]),f012,f0123]
assert all(a[0]<=b[1] and b[0]<=a[1]for a,b in zip(coef,check))
coeff=[(max(a[0],b[0]),min(a[1],b[1]))for a,b in zip(coef,check)]
rad=Uphys/h
err=[max(map(abs,coeff[k]))*rad**k for k in (1,2,3)]
rem=M*((Uphys+2*h)/(obs-Uphys))**4
raw=(N0[0]-sum(err)-rem,N0[1]+sum(err)+rem)
w=data(P);actualD=(d(w['D'][0][0])*(1-logD*Uphys),d(w['D'][1][1])/(1-logD*Uphys))
assert raw[0]>0 and actualD[0]>0
RR=(F(9837)*raw[0]/actualD[1],F(12001)*raw[1]/actualD[0])
print('real cubic variations',list(map(float,err)),'Cauchy fourth',float(rem))
print('physical complete p+x+r real full target |m|<=',float(Uphys),'N',list(map(float,raw)),'D',list(map(float,actualD)),'original repaired',list(map(float,RR)))
out=dict(scope='same physical original N6 beta8 AP full p/x/r angular/radial, actual Q outside .001 and exact fixed w; entire real bare m target |m|<=1/41472, not ambient',mass_radius=str(Uphys),complex_radius=str(obs),complex_bound=str(M),physical_node_masses=[str(v*h)for v in tt],native_raw_nodes=[[str(x)for x in v]for v in V],coefficients=[[str(x)for x in v]for v in coeff],variation=[str(x)for x in err],fourth_remainder=str(rem),raw=list(map(str,raw)),D=list(map(str,actualD)),fixed_w_repaired=list(map(str,RR)),inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (P,S,R,*paths)})
Path('e07_kl_wide_x_macro_q8_global_polar_mass_cubic.json').write_text(json.dumps(out,indent=2)+'\n')
