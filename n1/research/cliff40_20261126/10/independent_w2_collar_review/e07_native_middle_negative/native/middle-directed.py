import contextlib,io,runpy,sys,json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import isqrt
base=Path(__file__).resolve().parent/'denom.py'
assert sha256(base.read_bytes()).hexdigest()=='222dc27063459b31f0d44cf7484d1b7e815ec1ed02c0c4e5455984e513437e85'
sys.argv=[str(base)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(base,run_name='__main__')
g=c['env'];batch=c['batch'];B0=c['B0'];B3=c['B3'];LL=c['LL'];RR=c['RR']
C,I,sqr,ol=c['C'],c['I'],c['sqr'],c['ol']
# denom.py's diagnostics rebind its top-level z coordinate; restore the original
# exact dyadic gamma converter before extending the cached Fourier displacements.
batch.__globals__['z']=lambda x:C(float(x.real),float(x.imag))
def normf(mats,color=False):
 out=F(0)
 for M in mats:
  ii=range(0,len(M),3) if color else range(len(M))
  jj=range(0,len(M[0]),3) if color else range(len(M[0]))
  out+=ol(sum((sqr(M[i][j]) for i in ii for j in jj),I(0)))
 T=1<<120
 return F(isqrt((out.numerator*T*T+out.denominator-1)//out.denominator)+1,T)
w0=int(g['src'][0]);w1=int(g['plus'][w0,0])
J=list(map(int,g['I']))
assert w0 in J and w1 in J
# Exact gamma0 diagonal projected temporal port. Gamma0 = diag(1,1,-1,-1).
assert list(g['GAMMA'][0].diagonal())==[1,1,-1,-1]
T0=[];T1=[]
for w,(u,v) in enumerate([(w0,w1),(w1,w0)]):
 for sp in ([2,3] if w==0 else [0,1]):
  for co in range(3):
   T0.append([(12*J.index(u)+3*sp+co, C(1))])
   T1.append([(12*J.index(v)+3*sp+co, C(1))])
K33=normf([c['K']],color=True);K3w=normf([batch(RR,T0)],color=True)
Kw3=normf([batch(T1,LL)],color=True);Kww=normf([batch(T1,T0)],color=True)
for name,fac in [('33',K33),('3w',K3w),('w3',Kw3),('ww',Kww)]:assert 0<fac<1,name
assert 2*K33<1
J3=2/(1-2*K33)
P3=normf([batch(u,LL) for u in B3]);Q3=normf([batch(RR,u) for u in B0])
Pw=normf([batch(u,T0) for u in B3])+P3*J3*K3w
Qw=normf([batch(T1,u) for u in B0])+Kw3*J3*Q3
K=Kww+Kw3*J3*K3w
free=[]
for p in B3:
 row=[]
 for q in B0:
  Z=batch(p,q)
  row.append(sum(s*Z[i][i] for i,s in enumerate([1,1,-1,-1]))/216)
 free.append(row)
Mbase=normf([free])+P3*J3*Q3/216
Mp=Pw*Qw/216
# True log derivative bounds on symmetric angular intervals about either center.
def transport(Nlow,Dhi):
 for k in range(1,30):
  h=F(1,2**k)
  if 2*h*K>=1:continue
  QI=1/(1-2*h*K)
  d1=8+40*h+12*QI*K
  d2=48+6*(4*QI*K+(2*QI*K)**2)
  L0=Mbase+2*h*QI*Mp
  L1=2*QI**2*Mp;L2=(4*QI**2+16*K*QI**3)*Mp
  # Exact exp(d1 h) upper via geometric series.
  if d1*h>=1:continue
  Dh=Dhi/(1-d1*h)
  second=Dh*((d1*d1+d2)*L0+2*d1*L1+L2)
  loss=second*h*h/2
  if loss<Nlow/2:
   return [str(h),float(loss),float((Nlow-loss)/Dh),float(second)]
 return None
o=json.loads(Path('opposite-receipt.json').read_text())['results'][-1]
Dop=F(968,10**6) # ceiling from the directed bare kernel mean, with Pf<=1
Nop=F(889,10**15)
assert o['angular_cut']==32 and Dop>F(o['bare_kernel_mean_display'][1])+F(1,2**50) and Nop<F(o['exact'][0])
assert sha256(Path("opposite-receipt.json").read_bytes()).hexdigest()==Path("opposite.pinned.sha256").read_text().strip()
out=dict(status='EXACT_NEAR_BOTH_CENTERS_INTERMEDIATE_ANGLE_TRANSPORT_NOT_FULL_CONNECT',port_cap=[float(K33),float(K3w),float(Kw3),float(Kww)],Kfourth_after_first_three_upper=float(K),source_prefactors=[float(Pw),float(Qw),float(Mbase),float(Mp)],plus_center=transport(c['NL'],c['DH']),minus_center=transport(Nop,Dop),reference='physical shared exp(8 Re(w s q^-1)), original source/Pf')
print(json.dumps(out))
