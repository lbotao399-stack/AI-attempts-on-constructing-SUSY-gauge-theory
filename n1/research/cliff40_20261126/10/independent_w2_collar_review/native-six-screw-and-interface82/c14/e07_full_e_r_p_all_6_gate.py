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
rr=[]; ra=[]; ds=[]; t0_sym=None
for i in range(6):
 z=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 old=json.loads(Path(f'e07_full_e_plus_r_{i}.json').read_text())
 h48=rcheck(old); assert z['count']==356400
 assert F('0')<F(str(z['Rnorm']))<F('.00014')
 assert len(z['rows'])==1296 and z['maxP']<1.1 and z['maxQ']<1e-5
 # Explicit native Q residual source norm includes genuine r-induced clover change.
 eY=F(str(z['Ymax']))+F('1e-10'); eg=eY*F('5.1e-11')+F('8e-13')
 Lin=F(str(z['maxL']))+F('2e-9')
 if i==0:
  d0=json.loads(Path('e07_native_residual_budget_tight_0.json').read_text())
  E0=F(d0['true_column_Frobenius_error']); assert E0<F('7e-13')
  eg=eY*E0+F('8e-13')
  ke=2*(E0+F('1e-13'))+F('4e-13')
 else:ke=F('1.044e-10')
 b=1/(K-ke)
 # Additional mixed small Schur solve arithmetic/residual propagated with
 # both inverse geometric guards, in addition to exact native column error.
 xerr=b*(2*F('5.3e-14')+F('3e-15')+ke*F('.0007'))+F('1e-14')
 Perr=2*(60*b*ke/(1-b*ke)+F('2e-11'))*F('1.1')
 gerr=eg*(F('.001')+F('.0007'))+Lin*xerr+F('1e-14')
 Qerr=gerr*F('1.1')+F('1e-5')*Perr+F('1e-13')
 Dpad=F('5e-8'); Qpad=F('4e-13') if i==0 else F('2e-12')
 assert Qerr<Qpad-F('2e-13') and Perr<Dpad
 A0,B0=F(z['Q']),F(z['P'])
 rows=[list(map(lambda v:F(str(v)),w))for w in z['rows']]
 assert abs(sum(row[0]for row in rows)-1)<F('1e-13')
 assert abs(sum(w*v for w,v,_,_,_ in rows)-A0)<F('1e-20')
 assert abs(sum(w*p for w,_,p,_,_ in rows)-B0)<F('1e-12')
 absQ=F(0); dQ=F(0); second=F(0)
 for w,v,p,L,g in rows:
  L+=F('2e-9'); g+=F('2e-12'); p+=Dpad
  b0=g+L*F('.00014')*2/K
  delta=L*F('.00014')*2*r/K**2
  absQ+=w*p*b0; dQ+=w*p*(delta+b0*pl)*pf
  GA=F('.071')/K
  l1=48+8*GA; l2=48+16*(GA+GA*GA)
  g1=L*F('.00014')*2/K**2
  g2=L*F('.00014')*(4/K**2+8*F('.071')/K**3)
  angle=r/(1-r*r/4)
  # Along any true unit-speed quaternion great circle. p,r exact degree5
  # remain polynomials after these derivatives, so tighten via native rows.
  second+=w*p*(g2+2*l1*g1+(l1*l1+l2)*b0)/(1-l1*angle)
 # Since r Wilson sector unchanged, this is against exactly its degree5 rule
 # for the two original integrals. True changed w leaves δWilson linear e.
 # Qe native joint degree9×5 signed vector and constant marked shift.
 qmag=up_sqrt(sum(F(str(x))**2 for x in z['Qe']))+2*Qpad
 dW=r*(8*(abs(A0)+Qpad)+40*qmag)+absQ*wl*wl*EF/2
 Npad=Qpad+dQ*EF+dW
 Dlo=(B0-Dpad)*(1-wl-pl); Dhi=(B0+Dpad)/(1-wl-pl)
 vals=[a*h/b for a,h,b in product((A0-Npad,A0+Npad),Hrel,(Dlo,Dhi))]
 ratio=[min(vals),max(vals)]
 sgn = 1 if ratio[0]>0 else (-1 if ratio[1]<0 else 0)
 # Exact physical p tilt substitution at original p0=660/709
 # up to orientation. It is alpha-axis coordinate only that enters scale.
 rs=F(660,709)
 with localcontext() as ctx:
  ctx.prec=60
  scale=F(old['raw_common'])*h48*F((D(48)*D((1-rs).numerator)/D((1-rs).denominator)).exp())
 got=F(z['raw_common']); assert abs(got/scale-1)<F('1e-11')
 phys=[a*w for a,w in product((A0-Npad,A0+Npad),(got*(1-F('2e-7')),got/(1-F('2e-7'))))]
 ra.append((min(phys),max(phys)))
 if i==0:
  # Tangent inversion symmetry of the full S^3 geodesic cap. This need not
  # make pointwise physical F or H even; bound their odd covariance.
  even=second*angle*angle/2
  drift=dQ*EF+dW
  mean0=A0+Qpad+even; assert mean0<0
  hv=Hrel[0]*mean0+(Hrel[1]-Hrel[0])*drift/2
  assert hv<0
  t0_sym=dict(anchored_q_numeric=str(A0),anchored_q_error=str(Qpad),linear_cap_drift=str(drift),geodesic_even_pad=str(even),H_odd_coupling_cap=str((Hrel[1]-Hrel[0])*drift/2),corrected_average_raw_upper=str(hv),corrected_average_ratio_upper=str(hv/Dhi),same_common_pf_average_raw_upper=str(hv*got*(1-F('2e-7'))))
  print('t0 originally pointwise unresolved: actual tangent-symmetric Haar-w integrated corrected raw upper',float(hv),'ratio upper',float(hv/Dhi),'even pad',float(even))
 ds.append((Dlo*got*(1-F('2e-7')), Dhi*got/(1-F('2e-7'))))
 rr.append(dict(case=i,sign=sgn,Qe_cap=str(qmag),correlated_r_e_true_uncut_D=[str(Dlo),str(Dhi)],corrected_conditional_result_over_w=[str(a)for a in ratio]))
 print('actual three full SU2 e,p,r, true moving w cap',i,'ratio',list(map(float,ratio)),'Npad',float(Npad),'Y max',float(eY),'Q nodal pad',float(Qerr))
def total(ixs):
 l=sum(ra[i][0]for i in ixs);u=sum(ra[i][1]for i in ixs)
 c=[a*b for a,b in product((l,u),Hrel)]
 return min(c),max(c)
normal=['proxy', 'same physical uncut AP; positive W/Pf actually restored']
def ceil(f,n):
 u=10**n; t=f*u
 return str(F(-(-t.numerator//t.denominator),u))
def floor(f,n):return "-"+ceil(-f,n) if f<0 else ceil(f,n)
def intv(a,b,p=55):
 h=10**p;u=a*h;v=b*h
 return [str(F(u.numerator//u.denominator,h)),str(F(-(-v.numerator//v.denominator),h))]
def rel(ix):
 d1=sum(ds[i][0]for i in ix);d2=sum(ds[i][1]for i in ix)
 aa,bb=total(ix)
 vals=[x/y for x,y in product((aa,bb),(d1,d2))]
 return min(vals),max(vals)
out={}
# Exact cap of normalized S^3. θ_c=2 asin(r/2), and θ∈[r,r/(1-r²/4)].
pilo,pihi=F('3.14159265358979323846264338327950288'),F('3.14159265358979323846264338327950289')
amlo,amhi=r,r/(1-r*r/4)
Vlo=2*amlo**3*(1-amhi**2/6)**2/(3*pihi);Vhi=2*amhi**3/(3*pilo)
assert F('2.122e-22')<Vlo<Vhi<F('2.123e-22')
out['w_Haar_cap_meas']=intv(Vlo,Vhi,60)
for i in range(6):
 print('physical uncut positive AP marginal mass ratio relative to t2 at arbitrary w',i,float(ds[i][0]/ds[2][1]),float(ds[i][1]/ds[2][0]))
for key,ix in [('remaining',(0,3,4,5)),('paired',(1,2)),('all',tuple(range(6))),('positive_native',(1,3,4)),('negative_native',(0,2,5))]:
 l,u=total(ix)
 m,n0=rel(ix)
 z=[a*b for a,b in product((l,u),(Vlo,Vhi))]
 out[key]=dict(sheets=ix,unscaled_common_pf_raw=intv(l,u),same_physical_conditional=intv(m,n0,35),actual_restricted_Haar_cap_integral=intv(min(z),max(z),68))
 print(key,'native common mass raw',list(map(float,(l,u))),'same physical AP conditional',list(map(float,(m,n0))),'restricted integral',list(map(float,(min(z),max(z)))))
Path('e07_full_e_r_p_all_6_gate.json').write_text(json.dumps(dict(marked_w_chord=str(r),physical_full_SU2=['e','p','r'],sheets=rr,physical_sums=out,t0_symmetric_cap=t0_sym),indent=2))
