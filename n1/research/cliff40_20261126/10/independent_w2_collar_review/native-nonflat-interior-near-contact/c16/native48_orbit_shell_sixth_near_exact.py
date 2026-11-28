from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256 as H
from math import comb
import csv,json
p=Path('native48_orbit_shell_sixth_81_exact.py').read_text()
exec(p[:p.index('def read(n):')])
A=Path('native48_orbit_shell_sixth_near.cpp')
proof_hashes={a:H(Path(a).read_bytes()).hexdigest() for a in [
str(A),'native48_orbit_shell_sixth_4ax_data.py','native48_orbit_shell_sixth_4ax_input_125.txt','native48_orbit_shell_sixth_4ax_input_131.txt',
'near125.csv','near131.csv','native48_orbit_shell_sixth_4ax_raw_125.csv','native48_orbit_shell_sixth_4ax_raw_131.csv']}
assert D['deg']==237 and D['uniform_factors']==227 and 48+4*24+24<=237
exec(Path('native48_orbit_shell_sixth_4ax_data.py').read_text().split('n=int(sys.argv')[0])
assert post[13]==(1,7,4,3) and post[12]==(1,8,3,3)
x=(1,7,4,3);y=(1,7,4,4);b,p=co(y,x)
assert b==1 and p==0 and set(neighbors(y))&T=={x}
assert list(U[x])==[(7,0,0,1)]*3 and (*mm([(a,k-p) for a,k in [co(y,z) for z in neighbors(y) if z!=x]]),b)==(7,0,0,1)
def decode(q):
 q=list(map(Q,q)); R=[pad(tuple(q[i:i+2]),Q('1e-20')*max(map(abs,q[i:i+2]))) for i in range(0,12,2)]
 return [R[i] for i in [0,2,4,1,3,5]]
def rows(path):
 return {(int(l),int(i)):decode(r) for l,i,*r in csv.reader(open(path))}
def hit(a,b):return max(a[0],b[0])<=min(a[1],b[1])
P,R=rows('near125.csv'),rows('near131.csv')
assert len(P)==len(R)==73 and P.keys()==R.keys()
assert all(hit(a,b) for v in P for a,b in zip(P[v],R[v]))
for N,W in [(125,P),(131,R)]:
 r=next(csv.reader(open(f'native48_orbit_shell_sixth_4ax_raw_{N}.csv')))
 assert r[:4]==['0']*4 and all(hit(a,b) for a,b in zip(W[-1,-1],decode(r[4:])))
# Additional bounded insertion cannot increase pointwise ratio-to-base error.
# Existing model envelopes include one more original F7, which only enlarges them.
def radial_ref(l,i):
 return sum(Q(comb(24-l,i)*comb(l,j),comb(24,i+j))*P[0,i+j][0][1] for j in range(l+1))/(1-Err[0])
def strict(v):
 l,i=v;a=radial_ref(l,i)
 return [pad(q,ee*a) for q,ee in zip(P[v],Err)]
payload={}
def dp(a,n=40):
 def fixed(q):
  sign='-' if q<0 else '';d=str(abs(q)).zfill(n+1);return sign+d[:-n]+'.'+d[-n:]
 b=10**n;return fixed(a[0]*b//1),fixed(-(-a[1]*b//1))
# Store normalized by exact arbitrary positive reference 10^225. Fixed units,
# physical raw v=256^226*10^225*stored; physical raw k subtracts center 121.
for l,i in (v for v in P if v[0]>=0):
 X=strict((l,i))
 if l%2: assert all(X[j][0]<=0<=X[j][1] for j in [0,2,3,5]);X=[a if j in [1,4] else (Q(0),Q(0)) for j,a in enumerate(X)]
 else: assert all(X[j][0]<=0<=X[j][1] for j in [1,4]); X=[a if j not in [1,4] else (Q(0),Q(0)) for j,a in enumerate(X)]
 if l==2:
  assert all(X[j][0]<=0<=X[j][1] for j in [0,3]);X[0]=X[3]=(Q(0),Q(0)) # base and k exactly radial
 payload[f'{l},{i}']=[dp(tuple(v/10**225 for v in X[j]),54) for j in range(6)]
# Honest padded envelopes and arithmetic-only diagnostic are reported separately.
base=strict((0,12))[0]; k0=div(strict((0,12))[3],base); ss0=div(strict((0,12))[2],base)
j0=sub(div(strict((0,12))[5],base),mul(k0,ss0))
result={'active_actual':43,'distal_26':'pinned, not integrated','four_outer_pins_e0':[[5,3,4,3],[5,3,8,3],[13,15,4,3],[13,15,8,3]],'x':x,'deleted_true_C1':y,
         'raw_bank_rows':len(payload),'channel_order':['Z','Zs','Zss','Zk_centered','Zks_centered','Zkss_centered'],'scale':'raw values 256^226 * 10^225 * exported. Raw physical k uses exported k minus 121*exported paired value.',
         'sha256':proof_hashes,'raw_interval_overlaps':6*len(P),'restored_old_intervals_overlaps':12,
         'anchor_i12_mixed_log_kss':dp(j0,15),'anchor_i12_ss_over_z':dp(ss0,15),
         'anchor_i12_dipole_first_model_bound':dp(div(strict((1,12))[1],base),20),
         'anchor_i12_quad_second_model_bound':dp(div(strict((2,12))[2],base),20),
         'anchor_i12_arithmetic_only_dipole_first':dp(div(P[1,12][1],P[0,12][0]),25),
         'anchor_i12_arithmetic_only_quad_second':dp(div(P[2,12][2],P[0,12][0]),32),
         'bernstein_moments':payload}
Path('native48_orbit_shell_sixth_near_exact.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if k not in ('bernstein_moments','sha256')})
