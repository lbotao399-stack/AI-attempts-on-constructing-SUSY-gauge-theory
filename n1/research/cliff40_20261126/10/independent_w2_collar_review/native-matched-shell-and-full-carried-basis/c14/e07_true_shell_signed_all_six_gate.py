from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import factorial,isqrt
import json,sys
rW=F('1e-7'); h=[F('.0061636165631'),F('.0064407164864')]
a,b,l=map(F,(sys.argv[1],sys.argv[2],'.002')if len(sys.argv)>2 else('.005','.02','.002')); orig_range=[str(a),str(b)]
aw={'k':b/(1-b*b/4),'l':l/(1-l*l/4)}
K=1-2*F('.071'); wla=48*rW; pwa=4*F('.071')/K*2*rW/(1-F('.071')/K*2*rW)
Ww=1/(1-wla-pwa)
R=json.loads(Path('e07_full_e_r_p_all_6_gate.json').read_text())
wlo,whi=map(F,R['physical_sums']['w_Haar_cap_meas'])
pil,pih=F('3.14159265358979323846264338327950288'),F('3.14159265358979323846264338327950289')
def mass(lo,hi,k):
 # Haar density for chord x: 2/pi*x^2 sqrt(1-x²/4); exact original
 # Wilson exp(-24x²). Integrate integer powers with positive error guards.
 N=12; x=hi*hi; c=F(1);u=F(1); V=[]
 for j in range(N+1):
  V.append((c,u))
  c*=F(F(1,2)-j,j+1)*F(-1,4);u*=F(-24,j+1)
 tail_c,tail_u=c,u
 zz=[F(0)]*(2*N+1)
 for i,(c,u) in enumerate(V):
  for j,(d,v) in enumerate(V):zz[i+j]+=c*v
 val=sum(t*(hi**(k+3+2*i)-lo**(k+3+2*i))/(k+3+2*i)for i,t in enumerate(zz))
 er=(abs(tail_c)*x**(N+1)/(1-x/4)+abs(tail_u)*x**(N+1))*2*(hi**(k+3)-lo**(k+3))/(k+3)
 assert er<F('1e-25')*val
 return (val-er)*2/pih,(val+er)*2/pil
m={'k':mass(a,b,0),'l':mass(F(0),l,0)}
m2={'k':mass(a,b,2)[1]/m['k'][0]/(1-b*b/4)**2, 'l':mass(F(0),l,2)[1]/m['l'][0]/(1-l*l/4)**2}
assert m2['k']<F('.000245') and m2['l']<F('2.41e-6')
print('exact original physical cap/shell Wilson Haar and theta²',[(i,list(map(float,m[i])),float(m2[i]))for i in 'kl'])
def sq(v):
 g=10**30;v*=g*g;n=-(-v.numerator//v.denominator); a=isqrt(n)
 return F(a+(a*a<n),g)
def hull(obj):
 q=list(obj); return min(q),max(q)
pair=[]; pd=[]; bas=[]; pads=[]
for i in range(6):
 d=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text()); c=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 z={k:F(str(v))for k,v in d['projection_caps'].items()}; B0={k:F(str(v))for k,v in d['right_B'].items()}; C0=F(c['raw_common'])
 cd={i+j:z[i+j]+z[i+'A']*2/K*z['A'+j]for i,j in product('kl',repeat=2)}
 # Cancelling true pure exterior-reference Pf, not "quotient out" the active Pf.
 dh={'l':z['lA']*2/K*z['Al']}
 Bl={j:B0[j]+z[j+'A']*2/K*B0['A']for j in 'kl'}
 tL,tK=aw['l'],aw['k']; Xl=1/(1-2*cd['ll']*tL); EL=2*tL*Xl
 cd['kk']+=cd['kl']*EL*cd['lk']; dh['k']=z['kA']*2/K*z['Ak']+cd['kl']*EL*cd['lk']
 HB_k=Bl['k']+cd['kl']*EL*Bl['l']
 Ccap={}
 for j in 'kl':
  a=aw[j];pc=cd[j+j];b0=z[j+j]
  XC=1/(1-2*pc*a); XS=1/(1-2*b0*a); ct=pc*XC;st=b0*XS
  diff=dh[j]*XC*XS
  d1=8*diff;d2=16*diff*(1+ct+st)
  s1=8*st
  Spos=(1-s1*a,1/(1-s1*a))
  Ccap[j]=dict(XC=XC,ct=ct,d1=d1,d2=d2,s1=s1,R0=Spos)
  assert diff<F('.0031')
 B_A=F('.00014'); W0=F('4e-13') if i==0 else F('2e-12'); PD=F('5e-8');vQ=F(c['Q']);P0=F(c['P'])
 Qe=sq(sum(F(str(v))**2 for v in c['Qe']))+2*W0
 absq,dQ=F(0),F(0); errs={j:F(0)for j in 'kl'}
 for row,lu,ku in zip(c['rows'],d['left_nodal']['l'],d['left_nodal']['k']):
  re,_,P,L,g=[F(str(v))for v in row]; L+=F('2e-9');g+=F('2e-12'); P+=PD
  g0=g+L*2*B_A/K
  gg=L*B_A*2*rW/K**2
  dQ+=re*P*(gg+g0*pwa)/(1-pwa);absq+=re*P*g0
  FA={j:F(str(x))+F('2e-9')+L*2/K*z['A'+j]for j,x in [('k',ku),('l',lu)]}
  # True l moving Pf keeps correct k anchor mass and active source amplitudes.
  G_l=2*FA['l']*Bl['l']*Xl**2
  gA_k=g0+tL*G_l
  P_l=1/(1-8*Ccap['l']['ct']*tL)
  AK=FA['k']+FA['l']*EL*cd['lk']
  for j,AA,BB,ga,Pfac in [('l',FA['l'],Bl['l'],g0,F(1)),('k',AK,HB_k,gA_k,P_l)]:
   dd=Ccap[j]; tt=aw[j]
   f1=2*AA*BB*dd['XC']**2
   f2=(4+8*dd['ct'])*AA*BB*dd['XC']**2
   gA=ga+f1*tt
   # y=Q divided by positive bare reference. Its derivative rates use
   # difference of actual and bare projected local Wick, not the full Gershgorin pad.
   D1=(f1+dd['d1']*gA)/(1-dd['d1']*tt)
   D2=(f2+2*dd['d1']*f1+(dd['d2']+dd['d1']**2)*gA)/(1-dd['d1']*tt)
   # Reweight the odd remainder under non-even reference Pf: pay odd×odd.
   even=(dd['R0'][1]*D2/2+dd['s1']*dd['R0'][1]*D1)*m2[j]
   errs[j]+=re*P*Ww*Pfac*even
 dw=rW*(8*(abs(vQ)+W0)+40*Qe)+absq*wla*wla/(2*(1-wla))
 wpad=W0+dQ/(1-wla)+dw
 # Actual positive common W/Pf scale and bare reference factors.
 sc=(C0*(1-F('2e-7')),C0/(1-F('2e-7')))
 rK,rL=[Ccap[j]['R0']for j in 'kl']
 base=hull(x*y*k*l for x,y,k,l in product((vQ-wpad,vQ+wpad),sc,rK,rL))
 pad=sc[1]*(errs['l']*rK[1]+errs['k'])
 raw=(base[0]-pad,base[1]+pad); pair.append(raw); bas.append(base); pads.append(pad)
 den=(P0+PD)*Ww*C0/(1-F('2e-7'))/((1-8*Ccap['l']['ct']*tL)*(1-8*Ccap['k']['ct']*tK));pd.append(den)
 corr=hull(x*y for x,y in product(raw,h))
 print('true shell sheet',i,'signed baseline range',list(map(float,base)),'difference-Pf folded pad',float(pad),'corrected fixed-w raw',list(map(float,corr)))
tr=hull(x*y for x,y in product((sum(a for a,b in pair),sum(b for a,b in pair)),h))
sb=(sum(a for a,b in bas),sum(b for a,b in bas)); sd=sum(pads)
print('six pure-bare-reference centre bracket before H and remaining even-error total',list(map(float,sb)),float(sd),'required multiplier to sign all-six',float(-sb[1]/sd))
yc=hull(v*a*b*w for v,a,b,w in product(tr,m['k'],m['l'],(wlo,whi)))
ratio=tr[1]/sum(pd)
print('original ALL SIX same physical shell common full shell sign',list(map(float,tr)),'true uncut normalized upper',float(ratio),'physical joint integral',list(map(float,yc)))
def intv(a,b,n):
 q=10**n;a*=q;b*=q
 return [str(F(a.numerator//a.denominator,q)),str(F(-(-b.numerator//b.denominator),q))]
out=dict(scope='physical t0..t5 actual k full Haar annulus, l=.002 full Haar cap, e,p,r whole, marked w Haar cap with true H',k_chord_range=orig_range,ratio_upper=intv(ratio,ratio,45)[1],same_physical_H_corrected_raw_before_geometric_shell_masses=intv(*tr,55),shell_restricted_joint_integral=intv(*yc,80),per_sheet_raw_before_H=[intv(*v,55)for v in pair])
Path('e07_true_shell_signed_all_six_gate'+('_inner_005_010' if len(sys.argv)>2 else '')+'.json').write_text(json.dumps(out,indent=2))
