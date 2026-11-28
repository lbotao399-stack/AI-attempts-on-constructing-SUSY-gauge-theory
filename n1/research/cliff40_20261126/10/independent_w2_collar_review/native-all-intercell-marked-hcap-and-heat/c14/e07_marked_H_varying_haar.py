from pathlib import Path
exec(Path('e07_marked_actual_H.py').read_text().split('# Original coefficients beyond')[0])
# Choose a genuine open physical SU2 Haar chord cap for w. This moves q=w e
# at every theta but leaves the originally retained e subgroup intact.
r=F('1e-7'); ymp=F('.45'); du=r/ymp
assert 1-(x+r)**2>ymp**2 and .45<float(y)
zz=x+1j*float(y)
assert abs(1-zz**6)>1.9
# Uniform |1-exp(6iu)| lower, by angle variation and certified center gap from exact rational computation.
z0,z1=F(1),F(0)
for _ in range(6):z0,z1=z0*x-z1*y,z0*y+z1*x
assert (1-z0)**2+z1*z1>F('1.90')**2 and F('1.90')-6*du>F('1.89')
M0=4096
# Uniform finite numerator derivative including all exact retained negative modes.
L0=sum((k+1)**2*v[1]*Whi for k,v in bins.items())
K0=sum(max(map(abs,B[j]))/N**j for j in range(L))
Ltail=F(2)/pi[0]*M0*K0
Rd=sum(3*F(2)/F('1.89')*max(map(abs,B[a]))/M0**(a+1)for a in range(L))
Ri=tailInt/((L-1)*(N-1)**(L-1))
# Bound the actual H variation as difference of the common finite numerator
# plus two independent controlled Fourier+IBP tails and one sine rescaling.
p0=json.loads(Path('e07_marked_actual_H.json').read_text())
Hcenter=list(map(F,p0['H']))
dH=((L0+Ltail)*du+F(4)/pi[0]*(Rd+Ri)+max(map(abs,Hcenter))*du)/ymp
Hlo,Hhi=Hcenter[0]-dH,Hcenter[1]+dH
assert Hlo>0
# Fixed physical source does not have q/e in D4/B0; moving w changes q only.
# 120-dimensional projected resolvent throughout all 6 sheets and all theta.
project=F('.071'); cond=1-2*project
qeps=2*r; RG=project/cond # common active approximate G projected from verified full row replay
gdiff=F('.075')*F('.00014')*qeps/cond**2
p_log=4*RG*qeps/(1-RG*qeps)
Wlog=48*r # original six plaquettes of q, incl uncut marked W8
logtot=p_log+Wlog
assert logtot<F('1e-5')
# At original fixed w, uniform P<.912 and |Q|<7.15e-8 from actual
# Fourier coefficient magnitudes plus directed node-to-uniform pads.
rows=json.loads(Path('e07_whole_angle_directed.json').read_text())
scal=F(1,10**30)
def abs1(vals,col):
 from math import isqrt
 t=F(0); sc=10**30
 for aa in vals:
  a,b=map(F,(str(aa[0][col]),str(aa[1][col])))
  x=(a*a+b*b)*sc**2
  u=-(-x.numerator//x.denominator)
  z=isqrt(u)
  t+=F(z+(z*z<u),sc)
 return t
raw=[]; fexp=series(8*(1-x+r)); flo=series(8*(1-x-r))
F0,F1=Hlo*flo[0],Hhi*fexp[1]
print('actual physical marked cap chord',float(r),'angle radius',float(du),'certified H drift',float(dH),'uniform actual H',float(Hlo),float(Hhi),'H/uncut',float(F0),float(F1))
for i,d0 in enumerate(rows['sheets']):
 s=json.loads(Path(f'e07_whole_angle_{i}.json').read_text())
 # Polynomial bound from true basis replay; factor <=3 by Parseval for
 # continuous trig reconstruction. Prior N-radius already covers the native
 # node pads x3; the small extra allowance covers difference of two solves
 # (numerically cross-checked) and conversion.
 # Uniform raw wave pad based on prior per-node directed bound plus split/vs-unified <2e-13.
 gQ=abs1(s['nine_coeff'],0)+F(d0['N_radius'])+F('6.1e-13')
 gP=abs1(s['nine_coeff'],1)+F(d0['D_radius'])+F('6.1e-13')
 assert gQ<F('7.15e-8') and gP<F('.912')
 delta=(gP*gdiff+gQ*logtot)/(1-logtot)
 N0=F(d0['N_center']); pad=F(d0['N_radius'])+delta
 D0=F(d0['D_center']); Dpad=F(d0['D_radius'])
 denom=[(D0-Dpad)*(1-logtot),(D0+Dpad)/(1-logtot)]
 res=[a*b/c for a in (N0-pad,N0+pad)for b in (F0,F1)for c in denom]
 il,iu=min(res),max(res)
 assert (il>0 if i in (1,3,4) else iu<0)
 wt=F(d0['common_true_angle_weight'])
 nb=[a*b for a in (N0-pad,N0+pad)for b in (wt*(1-F('2e-7')),wt/(1-F('2e-7')))]
 raw.append((min(nb),max(nb)))
 print('sheet physical theta, true full Haar marked cap repaired local ratio bound',i,float(il),float(iu),'Nraw drift',float(delta))
zL=sum(a for a,b in raw); zU=sum(b for a,b in raw); assert zU<0
C=[a*b for a in (zL,zU)for b in (F0,F1)]
hMin,hMax=min(C),max(C)
Vmin=r**3/24
assert Vmin>F('1e-23') and hMax*Vmin<-F('1e-45')
print('true repaired physical six-angle sum uniform on complete marked SU2 Haar cap',float(hMin),float(hMax))
print('true restricted joint integral with moving full marked Haar cap, normalized physical e angle', '<',float(hMax*Vmin),'(common homogeneous frozen Pf units)')
def out(a,b,n=55):
 g=10**n; u=a*g; v=b*g
 return [str(F(u.numerator//u.denominator,g)),str(F(-(-v.numerator//v.denominator),g))]
Path('e07_marked_H_varying_haar.json').write_text(json.dumps(dict(marked_chord=str(r),H=out(Hlo,Hhi,18),six_repaired_raw_at_all_w=out(hMin,hMax),joint_subgroup_and_Full_haar_w_integral_upper=out(hMax*Vmin,hMax*Vmin)[1],full_outer_AP_not_claimed=True),indent=2))
