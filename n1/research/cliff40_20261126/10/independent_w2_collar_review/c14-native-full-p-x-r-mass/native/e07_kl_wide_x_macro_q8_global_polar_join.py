from pathlib import Path
from hashlib import sha256
from mpmath import iv
import json,sys
src=Path('e07_kl_wide_x_macro_q8_reverse_global_join.py').read_text()
exec(src[:src.index('new_paths=')])
mi=int(sys.argv[1]);assert mi in (0,1,-1,2)
mm={0:'0',1:'1e-8',-1:'-1e-8',2:'2e-8'}[mi]
if mi==0:
 f=J('e07_kl_wide_x_macro_q8_reverse_global_join.json')
 eq=[rd(f['N'])]+[sum(w*rd(f['x_radial'][str(j)][k])for j,w in enumerate(XW))for k in (1,2)]
else:
 name={1:'m8',-1:'minus8',2:'plus2e8'}[mi]
 f=J(f'e07_kl_wide_x_macro_q8_global_{name}_join.json');assert f['mass']==mm
 eq=[rd(f[k])for k in ('N','D_pstar','cap_D_pstar')]
A=[]
count=0; unused=[]
for sg in (-1,1):
 XR={};SX={}
 for i in range(3):
  L=range(14 if i<2 else 6); raw=[]
  for a in L:
   fn=f'e07_kl_wide_x_macro_q8_global_polar_{mi}_{sg:+d}_{i}_{a}.json'
   if '--partial' in sys.argv and not Path(fn).exists():
    unused.append(fn);continue
   f=J(fn);assert (f['xradial'],f['xangle'],f['mass'],f['p_sign'])==(i,a,mm,sg)
   rr=f['rows'];count+=len(rr)
   Z={(v['r'],v['n']):row(v)for v in rr}
   assert len(rr)==34 and set(Z)=={(r,j)for r in range(3)for j in range(14 if r<2 else 6)}
   AR={};SR={}
   for j in range(3):
    AR[j]=axis([Z[j,k]for k in range(6)])
    if j<2:SR[j]=angle([Z[j,k]for k in range(14)])
   SR[2],_,_=correct(ra,SR,AR)
   v=fsum([SR[j]for j in range(3)],RW)
   raw.append(v)
  if len(raw)==len(L):
   XR[i]=axis(raw[:6])
   if i<2:SX[i]=angle(raw)
 if len(XR)==3 and len(SX)==2:
  SX[2],_,_=correct(xa,SX,XR)
  A.append(fsum([SX[i]for i in range(3)],XW))
if '--partial' in sys.argv:
 print('verified physical p signs',len(A),'completed x bases',count//34,'of 68')
 if unused:sys.exit()
assert len(A)==2 and count==2312
# Only the antipodal raw sum is eligible for p radial moment extraction.
paired=mean(A);paired[0]*=G
T=fsum([eq,paired],[q('4/9'),q('5/9')])
N,D,C=T
DL=(D*(1-ell)).a;DH=(D/(1-ell)).b
cp=(t*C/(1-ell)/DL).b
assert DL>0
print('m',mm,'two actual unpaired pstar raw values',[a[0]for a in A])
print('p tilted true pair radial signed output',paired[0],'old orthogonal P output',eq[0])
print('m',mm,'actual full p-r-x angular/radial, raw',N,'true D',[DL,DH],'old repair >', (4900*N/DH).a if N.a>0 else (4900*N/DH).b,'quiet excluded cap bound',cp)
# Normalized [-1,1]-Haar polar rule is literally exact through d=5.
assert all( (F(0) if d%2 else (F(1) if d==0 else F(5,9)*F(3,5)**(d//2))) == (F(0) if d%2 else F(1,d+1)) for d in range(6))
fw=N/iv.mpf([DL,DH])*iv.mpf(['9837','12001'])
print('physical fixed w stronger enclosure using original H tail',fw)
if mi==0:assert N.a>0
out=dict(scope='native N6 beta8 AP indicated real mass, complete p and r SU2 chord-.002 radial+angular, complete x SU2, Q true .001 complement, physical fixed w and remaining exterior frozen',mass=mm,N=N._mpi_,D=[DL._mpi_,DH._mpi_],D_pstar=D._mpi_,cap_D_pstar=C._mpi_,quiet_cap_upper=cp._mpi_,fixed_w_ratio=fw._mpi_,p_tilt_true_N=paired[0]._mpi_,pstar_unpaired=[a[0]._mpi_ for a in A],fresh_atoms=count*72,pins=pins)
Path(f'e07_kl_wide_x_macro_q8_global_polar_{mi}_join.json').write_text(json.dumps(out,indent=2)+'\n')
