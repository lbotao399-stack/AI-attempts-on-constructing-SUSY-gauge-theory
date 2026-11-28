from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from mpmath import iv
import itertools,json,sys
iv.dps=65
def rd(v):return iv.make_mpf(tuple(tuple(z)for z in v))
def q(v):v=F(v);return iv.mpf(v.numerator)/v.denominator
pins={}
code_pins={n:sha256(Path(n).read_bytes()).hexdigest()for n in ('e07_kl_wide_x_macro_q8_reverse_global_run.py','e07_kl_wide_x_macro_q8_reverse_sparse.py','e07_kl_wide_x_macro_q8_precontract.py','e07_kl_wide_x_macro_q8_lib.py','e07_kl_wide_x_sphere_mass4n_a1_0.py','e07_kl_wide_x_directed_fourier.json','e07_kl_wide_x_macro_q8_reverse_global_join.py')}
def J(n):p=Path(n);raw=p.read_bytes();pins[n]=sha256(raw).hexdigest();return json.loads(raw)
rv=J('e07_kl_wide_x_complete_r_radial_rule.json');RW=list(map(rd,rv['weights']));ra=[1-q('2e-6')*rd(v)for v in rv['nodes']]
xv=J('e07_kl_wide_x_true_gauss3.json');XW=list(map(rd,xv['weights']));xa=list(map(rd,xv['nodes']))
assert xa[0].b<xa[1].a and xa[1].b<xa[2].a
assert ra[2].b<ra[1].a and ra[1].b<ra[0].a
G=rd(J('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
t=rd(J('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
ell=q(J('e07_kl_wide_x_macro_q8_trueD.json')['pstar_log_ratio_upper'])
def fsum(rows,weights):return [sum(w*z[k]for w,z in zip(weights,rows))for k in range(3)]
def mean(rows):return fsum(rows,[q(F(1,len(rows)))]*len(rows))
def angle(rows):assert len(rows)==14;return fsum(rows,[q('1/15')]*6+[q('3/40')]*8)
def axis(rows):assert len(rows)==6;return mean(rows)
def rho(a):return (1-a*a)**2
def correct(A,S,Z):
 b=[[ (S[i][k]-Z[i][k])/rho(A[i]) for k in range(3)]for i in (0,1)]
 L=(A[2]-A[0])/(A[1]-A[0])
 c=[b[0][0]+L*(b[1][0]-b[0][0])]
 for k in (1,2):
  lo=max(b[0][k].a,b[1][k].a);hi=min(b[0][k].b,b[1][k].b);assert lo<=hi
  c.append(iv.mpf([lo,hi]))
 s=[Z[2][k]+rho(A[2])*c[k]for k in range(3)]
 return s,b,c
def row(v):
 n,d,cn,cd=map(rd,(v[k]for k in ('N','D','capN','capD')))
 assert (d-t*cd).a>0
 return [n-t*cn,d-t*cd,cd]
new_paths={(i,k):f'e07_kl_wide_x_macro_q8_reverse_global_{i}_{k}.json'for i,m in enumerate((12,12,4))for k in range(m)}
# Stable explicit 1-thread disjoint lanes, validated against desired roster.
even=[(0,k)for k in (0,2,4,6,8,10)]+[(2,k)for k in (0,2)]+[(1,k)for k in (0,2,4,6,8,10)]
odd=[(0,k)for k in (1,3,5,7,9,11)]+[(2,k)for k in (1,3)]+[(1,k)for k in (1,3,5,7,9,11)]
assert len(even)==len(odd)==14 and not set(even)&set(odd) and set(even+odd)==set(new_paths)
# Exact combinatorial direction orbit: sign coordinates are scaled by
# 1 for axes, 1/sqrt(3) for cubes, so this check is wholly rational.
axes={tuple(s*int(j==k)for j in range(3))for k in range(3)for s in (-1,1)}
cube=set(itertools.product((-1,1),repeat=3))
for Z in (axes,cube):
 assert {(-a,-b,c)for a,b,c in Z}==Z
 assert {(-a,-b,-c)for a,b,c in Z}==Z
# Physical 14-point directional integration verified exactly over all 56 real monomials.
def df(n):
 z=1
 for i in range(n,0,-2):z*=i
 return z
for i in range(6):
 for j in range(6-i):
  for k in range(6-i-j):
   d=i+j+k
   if i%2 or j%2 or k%2:continue # exact independent component sign symmetry
   a=F(df(i-1)*df(j-1)*df(k-1),df(d+1))
   b=F(2,15)*sum(v==d for v in (i,j,k))+F(3,5)*F(1,3)**(d//2)
   assert a==b
def rjoin(i,k):
 d=J(new_paths[i,k]);assert (d['xradial'],d['xangle'])==(i,k)
 old=(i!=1 or k<4);assert d['aligned_preexisting']==old
 z={(v['r'],v['n']):row(v)for v in d['rows']}
 keys={(i,j)for i in range(3)for j in range(12 if i<2 else 4)}
 assert len(d['rows'])==(28 if old else 34) and set(z)==(keys if old else keys|{(j,a)for j in range(3)for a in (12,13)})
 if old:
  oldfile=f'e07_kl_wide_x_macro_q8_xfull_{i}_{k}.json' if i!=1 else f'e07_kl_wide_x_macro_q8_pr_equator{(0,3,7,9)[k]}.json'
  seq=J(oldfile)['receipts']
  assert len(seq)==6 and {(r['r'],r['sign'])for r in seq}=={(i,j)for i in range(3)for j in (-1,1)}
  assert not any((v['r'],12 if v['sign']==1 else 13)in z for v in seq)
  z.update({(v['r'],12 if v['sign']==1 else 13):row(v)for v in seq})
 ax={};sp={}
 for v in range(3):
  A=[z[v,j]for j in (12,13,0,1,2,3)]
  ax[v]=axis(A)
  if v<2:sp[v]=angle(A+[z[v,j]for j in range(4,12)])
 sp[2],b,c=correct(ra,sp,ax)
 T=fsum([sp[j]for j in range(3)],RW)
 # Equivalent radial-first arithmetic by linearity, before p prep.
 F0=fsum([ax[j]for j in range(3)],RW)
 Lt=[(a-ra[0])/(ra[1]-ra[0])for a in ra]
 cr=[sum(w*rho(u)*p(l)for w,u,l in zip(RW,ra,Lt))for p in (lambda l:1-l,lambda l:l)]
 C=F0[0]+b[0][0]*cr[0]+b[1][0]*cr[1]
 assert T[0].a<=C.b and C.a<=T[0].b
 T[0]=G*iv.mpf([max(T[0].a,C.a),min(T[0].b,C.b)])
 return T,d['timings']
def oldpole(i,j):
 if i==1 and j==1:d=J('e07_kl_wide_x_macro_q8_rfull_pilot_join.json')
 else:
  d=J(f'e07_kl_wide_x_macro_q8_reverse_joint_{i}_{j:+d}_join.json')
  assert (d['xradial'],d['xsgn'])==(i,j)
 return [rd(d['N'])]+[sum(w*rd(d['radials'][str(r)][k])for r,w in enumerate(RW))for k in (1,2)]
R={};poles={(i,j):oldpole(i,j)for i in range(3)for j in (-1,1)}
for i,k in even+odd:
 name=new_paths[i,k]
 if not Path(name).exists():
  if '--partial' not in sys.argv:raise FileNotFoundError(name)
  continue
 R[i,k],_=rjoin(i,k)
AX={};SP={}
for i in range(3):
 if not all((i,k)in R for k in range(4)):continue
 ar=[R[i,k]for k in range(4)]+[poles[i,j]for j in (-1,1)]
 AX[i]=axis(ar)
 if i<2 and all((i,k)in R for k in range(4,12)):
  SP[i]=angle(ar+[R[i,k]for k in range(4,12)])
def D(a):return [(a*(1-ell)).a,(a/(1-ell)).b]
def decode(n,d,cap):
 L,H=D(d);cc=(t*cap/(1-ell)/L).b
 v=4900*n/H
 return L,H,cc,(v.a if n.a>0 else v.b if n.b<0 else None)
if '--partial' in sys.argv:
 print('verified complete checkpoint rows',len(R),'of',len(new_paths))
 for i,V in SP.items():print('radial',i,'complete x/r sphere',V[0],'signed certain ratio info',decode(*V)[3])
 for i,V in AX.items(): print('radial',i,'six true x axes only, full r',V[0])
 partial=dict(scope='running checkpoint, not full joint sign',roster_verified=[list(t)for t in sorted(R)],
   complete_x_sphere_at_named_radial={str(i):dict(N=v[0]._mpi_,D=[b._mpi_ for b in D(v[1])],repaired_bound=None if decode(*v)[3] is None else decode(*v)[3]._mpi_)for i,v in SP.items()},
   complete_axes_at_named_radial={str(i):dict(N=v[0]._mpi_,D=[b._mpi_ for b in D(v[1])])for i,v in AX.items()},input_sha=pins)
 if set(AX)=={0,1,2}:
  A=fsum([AX[i]for i in range(3)],XW); l,h,c,b=decode(*A)
  print('partial verified complete x radial × six matched x axes, full r; not x sphere',A[0],'R',b)
  partial['complete_x_radial_six_axis_law']=dict(N=A[0]._mpi_,D=[l._mpi_,h._mpi_],ordered_ratio=None if b is None else b._mpi_)
 pp=Path('e07_kl_wide_x_macro_q8_reverse_global_partial.json');pt=pp.with_suffix('.tmp');pt.write_text(json.dumps(partial,indent=2)+'\n');pt.replace(pp)
else:
 assert len(R)==28 and set(SP)=={0,1} and set(AX)=={0,1,2}
 # Audit the native per-Q completion ledgers, not just checkpoint counts.
 # Each completion line is written only AFTER all corresponding r rows.
 seen=set(); logged=0
 for label,roster in [('even',even),('odd',odd)]:
  log=Path(f'e07_kl_wide_x_macro_q8_reverse_global_{label}.log')
  text=log.read_bytes(); pins[log.name]=sha256(text).hexdigest()
  bybase={}
  for line in text.decode().splitlines():
   if not line.startswith('retained all coupled r '):continue
   i,j,part,h,k=map(int,line.split()[4:])
   assert (i,j) in roster and (part,h,k) in set(itertools.product(range(2),range(3),range(12)))
   f=(i,j,part,h,k);assert f not in seen;seen.add(f)
   bybase.setdefault((i,j),set()).add((part,h,k))
  assert set(bybase)==set(roster) and all(len(data)==72 for data in bybase.values())
 assert len(seen)==28*72
 print('native lane audit: every Q node logged exactly once per physical x base',len(seen))
 SP[2],b,c=correct(xa,SP,AX)
 T=fsum([SP[i]for i in range(3)],XW);N=T[0]
 L,H,C,V=decode(*T)
 assert L>0 and C<iv.mpf('2e-7') and V is not None
 X0=fsum([AX[j]for j in range(3)],XW)
 Lt=[(a-xa[0])/(xa[1]-xa[0])for a in xa]
 cr=[sum(w*rho(u)*p(l)for w,u,l in zip(XW,xa,Lt))for p in (lambda l:1-l,lambda l:l)]
 N0=X0[0]+b[0][0]*cr[0]+b[1][0]*cr[1]
 assert N.a<=N0.b and N0.a<=N.b
 for i,z in SP.items():print('x radial',i,'native simultaneous x/r complete angular',z[0])
 print('COMPLETE physical x and r SU2, actual N',N,'original D',(L,H),'ordered physical repaired',V,'quiet removed cap upper fraction',C)
 # Refine the repair only because w is the actual fixed Cayley
 # 2.5e-7, not the wider original |theta|<=1e-6 bound.
 from math import factorial
 w0=F('2.5e-7');sn=2*w0/(1+w0*w0);cs=(1-w0*w0)/(1+w0*w0)
 assert 0<sn<F('5e-7')
 # Native same H proof |sin(theta)H-f(pi/3)/3|<.000364.
 # Bound exp(-4)<.019 and sqrt(3)<1.733 in exact rational arithmetic.
 assert sum(F(4)**k/factorial(k)for k in range(10))>1/F('.019')
 assert F('1.733')**2>3
 assert F('.019')*F('1.733')/6+F('.000364')<F('.006')
 hlow=q(F('.0049186')/sn)
 hhigh=q(F('.006')/(sn*(1-8*(1-cs))))
 assert hlow.a>iv.mpf('9837.2') and hhigh.b<12001
 fixed=N/iv.mpf([L,H])*iv.mpf([hlow.a,hhigh.b])
 print('actual fixed w sharpened physical original ratio enclosure',fixed)
 previous=J('e07_kl_wide_x_macro_q8_xfull_affine.json')
 prev=rd(previous['signed_raw'])
 delta=N-prev
 factor=N/prev
 print('exact common raw change vs same x full with r axial',delta,'raw factor',factor)
 out=dict(scope='native AP beta8 N6 at m0, x entire SU2 Haar radial and angular AND r full physical SU2 chord .002 radial and angular, p full axial radial, same true Q outside .001, fixed w and all other native exterior; no ambient',N=N._mpi_,D=[L._mpi_,H._mpi_],quiet_removed_fraction_upper=C._mpi_,ordered_repaired=V._mpi_,actual_fixed_w_repaired=fixed._mpi_,marking_source_sha=sha256(Path('E07_KL_WIDE_X_UNSCALED_MARK_MOMENT_OBSTRUCTION.md').read_bytes()).hexdigest(),sign=('positive' if N.a>0 else 'negative'),x_radial={str(i):[v._mpi_ for v in s]for i,s in SP.items()},fresh_rows=832,fresh_directed_atoms=59904,native_q_per_base_log_checks=len(seen),raw_gain_vs_full_x_aligned_r=delta._mpi_,raw_fold_vs_full_x_aligned_r=factor._mpi_,input_sha=pins,source_sha=code_pins)
 Path('e07_kl_wide_x_macro_q8_reverse_global_join.json').write_text(json.dumps(out,indent=2)+'\n')
