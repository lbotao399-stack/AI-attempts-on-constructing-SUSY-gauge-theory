from pathlib import Path
from mpmath import iv
import json
src=Path('e07_kl_wide_x_macro_q8_reverse_global_join.py').read_text()
exec(src[:src.index('new_paths=')])
mi=int(sys.argv[1]);assert mi in (-1,1,2)
mm={-1:"-1e-8",1:"1e-8",2:"2e-8"}[mi]
bind={-1:'minus8',1:'m8',2:'plus2e8'}[mi]
for n in ('e07_kl_wide_x_macro_q8_global_arb_wrad_shift.py','e07_kl_wide_x_macro_q8_global_arb_wrad_shift_batch.py','e07_kl_wide_x_macro_q8_global_arb.py','e07_kl_wide_x_macro_q8_global_wrad_shift_join.py','e07_kl_wide_x_macro_q8_global_wrad_moments.py',f'e07_kl_wide_x_{bind}_fourier.py',f'e07_kl_wide_x_{bind}_fourier.json','/tmp/susy-near-zero-archive.FvCEaK/ward_sample.py','/tmp/susy-near-zero-archive.FvCEaK/wilson_gauge.py'):
 pins[n]=sha256(Path(n).read_bytes()).hexdigest()

def load_block(w,ps):
 XR={};SX={}
 for i in range(3):
  raw=[]
  for a in range(14 if i<2 else 6):
   f=J(f'e07_kl_wide_x_macro_q8_global_wrad_shift_{mi}_{w}_{ps:+d}_{i}_{a}.json')
   assert (f['w_scalar'],f['p_sign'],f['mass'],f['xradial'],f['xangle'])==(f'{w}/5',ps,mm,i,a)
   rr=f['rows'];Z={(v['r'],v['n']):row(v)for v in rr}
   assert len(rr)==len(Z)==34 and set(Z)=={(r,j)for r in range(3)for j in range(14 if r<2 else 6)}
   A={j:axis([Z[j,k]for k in range(6)])for j in range(3)}
   B={j:angle([Z[j,k]for k in range(14)])for j in range(2)}
   B[2],_,_=correct(ra,B,A)
   raw.append(fsum([B[j]for j in range(3)],RW))
  XR[i]=axis(raw[:6])
  if i<2:SX[i]=angle(raw)
 SX[2],_,_=correct(xa,SX,XR)
 return fsum([SX[i]for i in range(3)],XW)
def pjoin(w):
 P=mean([load_block(w,-1),load_block(w,1)])
 E=load_block(w,0)
 P[0]*=G;E[0]*=G
 return fsum([E,P],[q('4/9'),q('5/9')])
A=[q('3/5'),q('4/5')]
V=[pjoin(w) for w in (3,4)]
source=J(f'e07_kl_wide_x_macro_q8_global_polar_{mi}_join.json');assert source['mass']==mm
# At the old wstar, the row is also pre-q-Wilson and pre-H.
A.append((1-q('0.00000025')**2)/(1+q('0.00000025')**2))
V.append([rd(source[k]) for k in ('N','D_pstar','cap_D_pstar')])
S=[a*a for a in A]
def project(d,f):
 moments=list(map(rd,M[d]))
 W=[]
 for j,x in enumerate(S):
  y,z=[v for i,v in enumerate(S)if i!=j]
  W.append((moments[2]-(y+z)*moments[1]+y*z*moments[0])/((x-y)*(x-z)))
 return sum(v[f]*w for v,w in zip(V,W)),W
M=J('e07_kl_wide_x_macro_q8_global_wrad_moments.json')
N,nw=project('H',0)
Dp,dw=project('D',1)
# Entire physical q and all other physical variables: compressed free
# all-ports bound .476; disjoint edges give combined delta <=2.
dist=4*abs(q(mm))/(1-2*abs(q(mm)))
ks=q('.476')+dist;gf=ks/(1-2*ks)
lp=4*gf*q('.008')/(1-gf*q('.008'))
assert lp.b<q('.35')
D=Dp*iv.mpf([iv.exp(-lp).a,iv.exp(lp).b])
assert D.a>0
for a,v in zip(A,V):print('original q scalar',a,'cofactor (before q Wilson/H)',v[0],'pstar D',v[1])
print('repaired full physical q SU2 N',N,'uncut same-law D',D,'ratio',N/D)
out=dict(scope='native N6 beta8 AP real nonzero mass, complete p and r original chord-.002 Haar, x full, Q true Haar outside .001, q=w full SU2; remaining exterior frozen; same uncut denominator',mass=mm,N=N._mpi_,D=D._mpi_,R=(N/D)._mpi_,D_pstar=Dp._mpi_,q_roster=[a._mpi_ for a in A],raw=[[[x._mpi_ for x in row]] for row in V],q_H_weights=[x._mpi_ for x in nw],q_D_weights=[x._mpi_ for x in dw],p_log_guard=lp._mpi_,fresh_native_atoms=204*34*72,pins=pins)
Path(f'e07_kl_wide_x_macro_q8_global_wrad_shift_{mi}_join.json').write_text(json.dumps(out,indent=2)+'\n')
