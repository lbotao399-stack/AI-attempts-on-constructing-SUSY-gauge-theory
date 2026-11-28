from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal as D,localcontext
from itertools import product
from math import factorial,isqrt
import json
A=Path('e07_true_shell_signed_cancellation.py').read_text()
exec(A[:A.index('def sq(')])
# Full original k physical Haar tilt under exp[48(k0−1)].
# Chebyshev-U moments exact, independently evaluate positive Bessel terms.
def bessel(n):
 x=F(24)**n/factorial(n);v=x
 for j in range(1,170):x*=F(576,j*(j+n));v+=x
 rem=x*F(576,170*(170+n))/(1-F(576,171*(171+n)))
 assert rem<v*F('1e-120')
 return v,v+rem
b1,b3,b5=map(bessel,(1,3,5))
bb3=(b3[0]/b1[1],b3[1]/b1[0]);bb5=(b5[0]/b1[1],b5[1]/b1[0])
x2=tuple((1+3*x)/4 for x in bb3)
x4=((5*bb5[0]+9*bb3[0]+2)/16,(5*bb5[1]+9*bb3[1]+2)/16)
es=(1-x2[1],1-x2[0]);es2=(1-2*x2[1]+x4[0],1-2*x2[0]+x4[1])
h48=(F('.002380396344231898'),F('.002380396344231900'))
assert F('.05')<es[0]<es[1]<F('.07') and F('.005')<es2[0]<es2[1]<F('.008')
print('full true positive k Wilson-Haar moments E s,s²',list(map(float,es)),list(map(float,es2)))
def hbox(s):
 s=list(s);return min(s),max(s)
def ebox(a,b,c):
 return hbox(x+y*z+v*w for x,y,z,v,w in product(a,b,es,c,es2))
def up(v):
 G=10**30;v*=G*G;j=-(-v.numerator//v.denominator);s=isqrt(j)
 return F(s+(s*s<j),G)
Qe0,Qe1,Qe2=F('2e-12'),F('1e-11'),F('2e-11')
errW,errL=F(0),F(0); sig=[]; sig_l0=[]; Dsum=[]; ss=[]; whole_l_abs=F(0)
for i in range(6):
 c=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 u=json.loads(Path(f'e07_quiet_k_full_poly_{i}.json').read_text())
 d=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text())
 z={k:F(str(v))for k,v in d['projection_caps'].items()};B={k:F(str(v))for k,v in d['right_B'].items()}
 assert u['count']==356400 and abs(F(u['Q'])-F(c['Q']))<F('1e-18') and abs(F(u['P'])-F(c['P']))<F('2e-12')
 assert u['max_k_Q_s1']<1e-6 and u['max_k_Q_c2']<1e-6
 assert abs(F(str(u['K_QP_c1'][0]))-F(u['quiet_k_c1']))<F('1e-18')
 assert abs(F(str(u['K_QP_at_s1'][0]))-F(c['Q'])-F(str(u['K_QP_c1'][0]))-F(str(u['K_QP_c2'][0])))<F('1e-18')
 box=lambda q,p:(F(str(q))-p,F(str(q))+p)
 Nq=ebox(box(c['Q'],Qe0),box(u['K_QP_c1'][0],Qe1),box(u['K_QP_c2'][0],Qe2))
 Pq=ebox(box(c['P'],F('5e-8')),box(u['K_QP_c1'][1],F('2e-7')),box(u['K_QP_c2'][1],F('3e-7')))
 assert Pq[0]>0
 v=[ebox(box(q,Qe0),box(y,Qe1),box(w,Qe2))for q,y,w in zip(c['Qe'],u['K_Qe_c1'],u['K_Qe_c2'])]
 Qnorm=up(sum(max(abs(a),abs(b))**2 for a,b in v))
 C={a+b:z[a+b]+z[a+'A']*2/K*z['A'+b]for a,b in product('kl',repeat=2)}
 BB={a:B[a]+z[a+'A']*2/K*B['A']for a in 'kl'}
 ck=C['kk']; pp=(1+2*ck)**4; tk=2/(1-2*ck)
 # Actual e/p/r/w conditioned source ports AFTER arbitrary full physical k.
 ca=F('.071')/K+z['Ak']/K*tk*z['kA']/K
 wt=2*rW;lp=4*ca*wt/(1-ca*wt);lw=48*rW
 assert lp+lw<F('1e-5')
 dl=aw['l']
 assert ck+C['kl']*2*dl/(1-2*C['ll']*dl)*C['lk']<F('.018')
 bl=BB['l']+C['lk']*tk*BB['k'];cl=C['ll']+C['lk']*tk*C['kl']
 tlf=1/(1-2*cl*dl); cl2=cl*tlf; lpf=8*cl2
 W_err,Qabs,Lerr=F(0),F(0),F(0); Labs=F(0)
 for row,ls,ks in zip(c['rows'],d['left_nodal']['l'],d['left_nodal']['k']):
  w,_,P,L,g=[F(str(x))for x in row]; P=(P+F('5e-8'))*pp; L+=F('2e-9');g+=F('2e-12')
  Ak=F(str(ks))+F('2e-9')+L*2/K*z['Ak']
  Al=F(str(ls))+F('2e-9')+L*2/K*z['Al']+Ak*tk*C['kl']
  La=L/K+Ak*tk*z['kA']/K; Baa=B['A']/K+z['Ak']/K*tk*BB['k']
  g0=g+L*2/K*B['A']+Ak*tk*BB['k']
  dg=La*Baa*wt/(1-ca*wt)
  W_err+=w*P*(dg+g0*lp)/(1-lp); Qabs+=w*P*g0
  # Actual l even curvature under all physically varying k: source g0 and
  # native P anchored to both original e and now the true full k overlap.
  g1=2*Al*bl*tlf*tlf;g2=(4+8*cl2)*Al*bl*tlf*tlf
  zz=16*(cl2+cl2*cl2)
  lf=(g2+2*lpf*g1+(zz+lpf*lpf)*(g0+dl*g1))/(1-lpf*dl)
  Lerr+=w*P*lf*m2['l']/2/(1-lp-lw)
  # Future fully released l radial coefficients. Uniform attached physical bound,
  # not evidence their signed integral has this sign.
  gl10=2*Al*bl;gl20=(4+8*cl)*Al*bl
  fl0=(gl20+16*cl*gl10+(16*(cl+cl*cl)+(8*cl)**2)*g0)/2
  Pfull=(1+2*cl)**4; glstep=Al*bl*2/(1-2*cl)
  l2full=Pfull*glstep+g0*(Pfull-1)+fl0
  Labs+=w*P*(fl0*es[1]+l2full*es2[1])/(1-lp-lw)
 dw=rW*(8*max(map(abs,Nq))+40*Qnorm)+Qabs*lw*lw/(2*(1-lw))
 delQ=W_err/(1-lw)+dw
 C0=F(c['raw_common'])
 ww=(C0*(1-F('2e-7')),C0/(1-F('2e-7')))
 sig.append(hbox(x*y for x,y in product((Nq[0]-delQ-Lerr,Nq[1]+delQ+Lerr),ww)))
 sig_l0.append(hbox(x*y for x,y in product((Nq[0]-delQ,Nq[1]+delQ),ww)))
 whole_l_abs+=ww[1]*Labs
 Dsum.append((Pq[0]*ww[0]*(1-lp-lw)*(1-lpf*dl),Pq[1]*ww[1]/((1-lp-lw)*(1-lpf*dl))))
 errW+=delQ*ww[1];errL+=Lerr*ww[1]
 ss.append(dict(sheet=i,Q_after_complete_k=list(map(str,Nq)),P_after_complete_k=list(map(str,Pq)),coposed_w_transport_pad=str(delQ),l_even_after_true_k_pad=str(Lerr)))
 print('actual complete k source c2',i,u['K_QP_c2'],'full Q,P',list(map(float,Nq)),list(map(float,Pq)),'w/l pads',float(delQ),float(Lerr))
N=hbox(x*y for x,y in product((sum(a for a,b in sig),sum(b for a,b in sig)),h))
l_base_upper=sum(b for a,b in sig_l0); assert l_base_upper<0
need=-l_base_upper
assert whole_l_abs>need
print('NEXT MISSING signed fully released l correction before H: strict upper must be less than',float(need),'current same-law unsigned bound',float(whole_l_abs),'times threshold',float(whole_l_abs/need))
D=(sum(a for a,b in Dsum),sum(b for a,b in Dsum))
assert N[1]<0<D[0]
tot=hbox(x*y*b*w for x,y,b,w in product(N,h48,m['l'],(wlo,whi)))
ol=json.loads(Path('e07_shell_k_hessian_closure.json').read_text())
sn=tuple(map(F,ol['full_actual_repaired_joint_shell_mass']))
compl=(tot[0]-sn[1],tot[1]-sn[0]); assert compl[1]<0
Dk_full=hbox(x*y*l*w for x,y,l,w in product(D,h48,m['l'],(wlo,whi)))
# True uncut complement denominator also positive: all native shell density
# at k vs complete k bounded by original rank-8 physical positive Pf factors.
D_shell_upper=Dk_full[1]*m['k'][1]/h48[0]*(1+F('.036'))**4/(1-F('.036'))**4
Dkc=(Dk_full[0]-D_shell_upper,Dk_full[1]);assert Dkc[0]>0
ratio=hbox(x/y for x,y in product(compl,Dkc))
print('all six actual closed complete k vs original annulus',list(map(float,tot)),list(map(float,sn)))
print('actual same-law entire k complement with l,w caps',list(map(float,compl)),'same uncut positive D',list(map(float,Dkc)),'mean ratio',list(map(float,ratio)))
def intv(a,b,n):
 q=10**n;a*=q;b*=q
 return [str(F(a.numerator//a.denominator,q)),str(F(-(-b.numerator//b.denominator),q))]
Path('e07_full_k_c2_conditioned_complement_gate.json').write_text(json.dumps(dict(full_physical_k=True,physical_l_cap='.002',physical_w_cap='1e-7',same_native_repaired_full_k_raw=intv(*tot,82),conditioned_k_complement_old_annulus_signed=intv(*compl,82),actual_uncut_positive_D_on_complement=intv(*Dkc,82),same_native_normalized_complement=intv(*ratio,40),next_full_l_signed_budget_before_H=intv(need,need,57)[0],next_full_l_current_unsigned_bound=intv(whole_l_abs,whole_l_abs,57)[1],sheets=ss),indent=2))
