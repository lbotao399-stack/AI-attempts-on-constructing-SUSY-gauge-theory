from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from mpmath import iv
import json
iv.dps=65
def read(v):return iv.make_mpf(tuple(tuple(t)for t in v))
def q(v):
 v=F(v);return iv.mpf(v.numerator)/v.denominator
sha={}
def J(n):
 p=Path(n);raw=p.read_bytes();sha[p.name]=sha256(raw).hexdigest();return json.loads(raw)
RG=J('e07_kl_wide_x_true_gauss3.json')
X=list(map(read,RG['weights'])); A0=list(map(read,RG['nodes']))
R=list(map(read,J('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
g=read(J('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
t=read(J('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
ell=q(J('e07_kl_wide_x_macro_q8_trueD.json')['pstar_log_ratio_upper'])
def row(a,xi,az=None):
 assert a['xradial']==xi
 if az is not None:assert a['xaz']==az and a['angular_rule']=='axis/cube'
 L=a['receipts'];assert len(L)==6 and {(v['r'],v['sign'])for v in L}=={(i,j)for i in range(3)for j in (-1,1)}
 n,d=[sum(R[v['r']]/2*(read(v[k])-t*read(v['cap'+k]))for v in L)for k in ('N','D')]
 assert d.a>0
 dc=sum(R[v['r']]/2*read(v['capD']) for v in L)
 return n,d,dc
# Exact check of the full cubature moment identities in pure Fractions.
def dfac(n):
 a=1
 for i in range(n,0,-2):a*=i
 return a
for a in range(6):
 for b in range(6-a):
  for c in range(6-a-b):
   deg=a+b+c
   ref=F(0) if (a%2 or b%2 or c%2) else F(dfac(a-1)*dfac(b-1)*dfac(c-1),dfac(deg+1))
   # Angular rule includes both signs of each component; any odd
   # monomial vanishes exactly. For even sums, axis-only and cube terms.
   got=F(0) if (a%2 or b%2 or c%2) else F(2,15)*sum(deg==z for z in (a,b,c))+F(3,5)*F(1,3)**(deg//2)
   assert ref==got
Fs={}; AX={}
for r in (0,2):
 A=[row(J(f'e07_kl_wide_x_macro_q8_xfull_{r}_{a}.json'),r,a)for a in range(4)]
 A.extend(row(J(f'e07_kl_wide_x_macro_q8_pr_rad{r}_x{s:+d}.json'),r)for s in (-1,1))
 AX[r]=tuple(sum(z[k]for z in A)/6*(g if k==0 else 1)for k in range(3))
 if r==0:
  B=[row(J(f'e07_kl_wide_x_macro_q8_xfull_0_{a}.json'),r,a)for a in range(4,12)]
  Fs[0]=tuple((q('1/15')*sum(z[k]for z in A)+q('3/40')*sum(z[k]for z in B))*(g if k==0 else 1)for k in range(3))
M=[row(J(f'e07_kl_wide_x_macro_q8_pr_equator{j}.json'),1)for j in (0,3,7,9)]
M.extend((row(dict(J(f'e07_kl_wide_x_macro_q8_pr_x{s:+d}.json'),xradial=1),1) for s in (-1,1)))
AX[1]=tuple(sum(z[k]for z in M)/6*(g if k==0 else 1)for k in range(3))
mid=J('e07_kl_wide_x_macro_q8_polar_join.json')
# Middle D(p*) from EXACT Haar moments of [1,s,u,s²,su,u²].
Ms=[q(a)for a in (1,'1/3','1/3','1/5','1/15','1/5')]
mDC=[]
for z in (-1,0,1):
 W=q('4/9' if z==0 else '5/18')
 vv=[]
 for a in range(6):
  rec=J(f'e07_kl_wide_x_macro_q8_pr_equator{a}.json' if z==0 else f'e07_kl_wide_x_macro_q8_pr_polar{z:+d}_{a}.json')
  assert rec['xradial']==1 and rec['xaz']==a
  if z:assert rec['xpolar']==z
  vv.append(row(rec,1)[2])
 mDC.append(W*sum(vv)/6)
Fs[1]=(read(mid['raw']),sum(w*z for w,z in zip(Ms,map(read,mid['exact_squared_component_polys'][1]))),sum(mDC))
# True polynomial closure: after p/r/Q integration the numerator has
# total degree <=5 in x quaternion. Both angular laws kill all odd
# directional monomials, agree for directional degrees 0 and 2, so
# only directional degree 4 remains in the difference. Its factor
# (1-x0^2)^2 leaves a degree<=1 x0 polynomial. D and capD degree<=4
# therefore leave a constant, checked independently at these x0 nodes.
rho=[(1-z*z)**2 for z in A0]
B=[[ (Fs[i][k]-AX[i][k])/rho[i] for k in range(3)]for i in (0,1)]
L=(A0[2]-A0[0])/(A0[1]-A0[0])
S=[B[0][0]+L*(B[1][0]-B[0][0])]
for k in (1,2):
 lo=max(B[0][k].a,B[1][k].a);hi=min(B[0][k].b,B[1][k].b);assert lo<=hi
 S.append(iv.mpf([lo,hi]))
Fs[2]=tuple(AX[2][k]+rho[2]*S[k]for k in range(3))
assert all(n.a>0 or n.b<0 for n,_,_ in Fs.values())
print('quartic angular correction from actual low and middle; exact high affine continuation',S)
for i,(N,D,DC) in Fs.items():print('real sphere at radial node',i,'joined raw',N,'D(p*) anchor',D)
total=sum(w*Fs[i][0]for i,w in enumerate(X))
# Independent orientation of arithmetic: sum the angular correction
# exactly through the radial rule first, then add the six-axis averages.
axis_total=sum(w*AX[i][0]for i,w in enumerate(X))
lams=[(z-A0[0])/(A0[1]-A0[0])for z in A0]
c0=sum(w*r*(1-v)for w,r,v in zip(X,rho,lams))
c1=sum(w*r*v for w,r,v in zip(X,rho,lams))
n_alt=axis_total+B[0][0]*c0+B[1][0]*c1
assert total.a<=n_alt.b and n_alt.a<=total.b
total=iv.mpf([max(total.a,n_alt.a),min(total.b,n_alt.b)])
D=sum(w*Fs[i][1]for i,w in enumerate(X))
Dlo=(D*(1-ell)).a;Dhi=(D/(1-ell)).b
assert Dlo>0 and (total.a>0 or total.b<0)
e=4900*total/Dhi
b=e.a if total.a>0 else e.b
capD=sum(w*Fs[i][2]for i,w in enumerate(X))*t
cap_upper=(capD/(1-ell)/Dlo).b
assert cap_upper<iv.mpf('2e-7')
print('macro quiet complement actual original D share >',(1-cap_upper).a)
print('native joint complete x radial and S2, common raw',total,'actual original D',[Dlo,Dhi],'original repaired ordered bound',b)
v=dict(scope='native full x Haar SU2 with entire angular S2 and radial support, complete p/r axial radial in fixed true orientations, macro true Q outside chord .001, w original fixed, N6 beta8 AP at bare m0; no ambient other exterior',signed_raw=total._mpi_,D=[Dlo._mpi_,Dhi._mpi_],ordered_original_repair=b._mpi_,sign=('positive' if total.a>0 else 'negative'),physical_quiet_cap_fraction_upper=cap_upper._mpi_,quartic_correction_low_mid=[[z._mpi_ for z in y]for y in B],quartic_correction_high=[z._mpi_ for z in S],radials={str(i):[n._mpi_,d._mpi_,dc._mpi_] for i,(n,d,dc) in Fs.items()},pins=sha)
Path('e07_kl_wide_x_macro_q8_xfull_affine.json').write_text(json.dumps(v,indent=2)+'\n')
