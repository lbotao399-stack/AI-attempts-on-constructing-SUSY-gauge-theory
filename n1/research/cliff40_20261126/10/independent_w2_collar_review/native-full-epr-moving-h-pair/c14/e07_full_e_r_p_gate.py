from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from math import factorial,isqrt
from itertools import product
import json
r=F('1e-7'); cap=json.loads(Path('e07_marked_H_varying_haar.json').read_text()); assert F(cap['marked_chord'])==r
Hrel=[F('.0061636165631'),F('.0064407164864')]
K=1-2*F('.071')
pl=4*F('.071')/K*2*r/(1-F('.071')/K*2*r); wl=48*r
pf=1/(1-pl); EF=1/(1-wl)
def up_sqrt(f):
 s=10**30;a=f*s*s; n=-(-a.numerator//a.denominator); j=isqrt(n)
 return F(j+(j*j<n),s)
def rcheck(z):
 with localcontext() as ctx:
  ctx.prec=85
  def b(k):
   a=D(24)**k/D(factorial(k)); v=a
   for j in range(1,230):a*=D(576)/(j*(j+k));v+=a
   assert a/v<D('1e-150')
   return v
  pp=[D(1)]; mm=[]; w8=[b(k+1)for k in range(6)]
  for j in range(6):
   mm.append(F(D(48)**j*sum(p*(k+1)*w8[k]/w8[0]for k,p in enumerate(pp))))
   zz=[D(0)]*(len(pp)+1)
   for i,a in enumerate(pp):
    zz[i]+=a
    if i:zz[i-1]-=a/2
    zz[i+1]-=a/2
   pp=zz
  u,v,m=[list(map(F,z[k]))for k in ('r_radial_nodes','r_radial_weights','r_radial_moments')]
  assert min(v)>0 and min(u)>0 and max(u)<96
  assert max(abs(a-b)for a,b in zip(m,mm))<F('1e-60')
  assert max(abs(sum(w*x**j for w,x in zip(v,u))-m)for j,m in enumerate(mm))<F('1e-60')
  # Analytical icosahedron: independent signs kill odd monomials. With z=phi^2,
  # z^2=3z-1, (1+z)^2=5z. Pure fourth numerator (1+z^2)/3=z,
  # cross fourth z/3; dividing by 5z gives 1/5,1/15 respectively.
  z2=(-1,3)
  assert (1+z2[0],z2[1]+2)==(0,5) and (1+z2[0],z2[1])==(0,3)
  assert F(3,3*5)==F(1,5) and F(1,3*5)==F(1,15)
  h48=(-D(48)).exp()*2*w8[0]/48
  assert abs(h48-D(z['h48']))<D('1e-50') and h48>D('.0023')
  return F(h48)
# Across r product rows: true e centre P and cofactor shifts weighted with actual
# r quadrature, not frozen r universal gmax. Wilson residual separate.
# Prove coefficient amplification in each radial variable separately. Tensor
# interpolation uses y integer controls entirely inside all actual support axes.
def vamp(n):
 total=F(0)
 for i in range(n+1):
  p=[F(1)];d=1
  for j in range(n+1):
   if i==j:continue
   q=[F(0)]*(len(p)+1)
   for k,v in enumerate(p):q[k]-=j*v;q[k+1]+=v
   p=q;d*=i-j
  total+=sum(abs(v/d)for v in p)
 return total
assert vamp(5)<100 and vamp(9)<10000
assert vamp(5)**2*vamp(9)*1000*F('1e-60')<F('1e-47')
rr=[]; ra=[]
for i in (1,2):
 z=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 old=json.loads(Path(f'e07_full_e_plus_r_{i}.json').read_text())
 h48=rcheck(old); assert z['count']==356400
 assert F('0')<F(str(z['Rnorm']))<F('.00014')
 assert len(z['rows'])==1296 and z['maxP']<1.1 and z['maxQ']<1e-5
 # Explicit native Q residual source norm includes genuine r-induced clover change.
 eY=F(str(z['Ymax']))+F('1e-10'); eg=eY*F('5.1e-11')+F('8e-13')
 Lin=F(str(z['maxL']))+F('2e-9')
 ke=F('1.044e-10'); b=1/(K-ke)
 # Additional mixed small Schur solve arithmetic/residual propagated with
 # both inverse geometric guards, in addition to exact native column error.
 xerr=b*(2*F('5.3e-14')+F('3e-15')+ke*F('.0007'))+F('1e-14')
 Perr=2*(60*b*ke/(1-b*ke)+F('2e-11'))*F('1.1')
 gerr=eg*(F('.001')+F('.0007'))+Lin*xerr+F('1e-14')
 Qerr=gerr*F('1.1')+F('1e-5')*Perr+F('1e-13')
 Dpad=F('5e-8'); Qpad=F('2e-12')
 assert Qerr<Qpad-F('2e-13') and Perr<Dpad
 A0,B0=F(z['Q']),F(z['P'])
 rows=[list(map(lambda v:F(str(v)),w))for w in z['rows']]
 assert abs(sum(row[0]for row in rows)-1)<F('1e-13')
 assert abs(sum(w*v for w,v,_,_,_ in rows)-A0)<F('1e-20')
 assert abs(sum(w*p for w,_,p,_,_ in rows)-B0)<F('1e-12')
 absQ=F(0); dQ=F(0)
 for w,v,p,L,g in rows:
  L+=F('2e-9'); g+=F('2e-12'); p+=Dpad
  b0=g+L*F('.00014')*2/K
  delta=L*F('.00014')*2*r/K**2
  absQ+=w*p*b0; dQ+=w*p*(delta+b0*pl)*pf
 # Since r Wilson sector unchanged, this is against exactly its degree5 rule
 # for the two original integrals. True changed w leaves δWilson linear e.
 # Qe native joint degree9×5 signed vector and constant marked shift.
 qmag=up_sqrt(sum(F(str(x))**2 for x in z['Qe']))+2*Qpad
 dW=r*(8*(abs(A0)+Qpad)+40*qmag)+absQ*wl*wl*EF/2
 Npad=Qpad+dQ*EF+dW
 Dlo=(B0-Dpad)*(1-wl-pl); Dhi=(B0+Dpad)/(1-wl-pl)
 vals=[a*h/b for a,h,b in product((A0-Npad,A0+Npad),Hrel,(Dlo,Dhi))]
 ratio=[min(vals),max(vals)]
 assert ratio[0]>0 if i==1 else ratio[1]<0
 # Exact physical p tilt substitution at original p0=660/709
 # up to orientation. It is alpha-axis coordinate only that enters scale.
 rs=F(660,709)
 with localcontext() as ctx:
  ctx.prec=60
  scale=F(old['raw_common'])*h48*F((D(48)*D((1-rs).numerator)/D((1-rs).denominator)).exp())
 got=F(z['raw_common']); assert abs(got/scale-1)<F('1e-11')
 phys=[a*w for a,w in product((A0-Npad,A0+Npad),(got*(1-F('2e-7')),got/(1-F('2e-7'))))]
 ra.append((min(phys),max(phys)))
 rr.append(dict(case=i,Qe_cap=str(qmag),correlated_r_e_true_uncut_D=[str(Dlo),str(Dhi)],corrected_conditional_result_over_w=[str(a)for a in ratio]))
 print('actual three full SU2 e,p,r, true moving w cap',i,'ratio',list(map(float,ratio)),'Npad',float(Npad),'Y max',float(eY),'Q nodal pad',float(Qerr))
raw0=sum(a for a,b in ra);raw1=sum(b for a,b in ra)
both=[a*b for a,b in product((raw0,raw1),Hrel)]
assert max(both)<0
fullcap=r**3/24*max(both)
print('common physical t1+t2 full e+p+r and w Haar cap',float(min(both)),float(max(both)),'restricted integrated upper',float(fullcap))
def ceil(f,n):
 u=10**n; t=f*u
 return str(F(-(-t.numerator//t.denominator),u))
Path('e07_full_e_r_p_gate.json').write_text(json.dumps(dict(pair=rr,marked_w_chord=str(r),physical_two_whole_SU2=['e','p','r'],whole_pair_raw_upper=ceil(max(both),50),whole_pair_cap_integrated_upper=ceil(fullcap,65)),indent=2))
