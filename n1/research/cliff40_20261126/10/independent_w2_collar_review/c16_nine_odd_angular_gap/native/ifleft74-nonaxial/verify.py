from fractions import Fraction as Q
from math import comb,prod
from pathlib import Path
from hashlib import sha256
import csv,json
D=Path('ifleft74-nonaxial')
src=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(src[src.index('def add'):src.index('def raw')])
a=Path('ifleft74/verify.py').read_text()
exec(a[a.index('def pr('):a.index('A,B=rd')])
def pick(f):
 out={}
 for row in csv.reader(open(f)):
  h=row[0];v=list(map(Q,row[1:]));assert v[:2]==[1,1] and len(v)==14
  out[h]=[tuple(v[i:i+2]) for i in range(2,14,2)]
 return out
def inter(x,y):
 assert max(x[0],y[0])<=min(x[1],y[1])
 return max(x[0],y[0]),min(x[1],y[1])
def common(a,b):
 return [inter(x,y) for x,y in zip(a,b)]
A,B=[pick(D/f'raw{n}.csv') for n in (125,131)]
assert set(A)==set(B)=={f'coefficient{i}' for i in range(7)}
C=[common(A[f'coefficient{i}'],B[f'coefficient{i}']) for i in range(7)]
Q0=C[0][0][0];assert Q0>0
C=[[div(u,(Q0,Q0)) for u in x] for x in C]
def plus(seq):
 a=(Q(0),)*2
 for e in seq:a=add(a,e)
 return a
def sc(a,w):return mul(a,(Q(w),Q(w)))
def lp(k,x):
 if k==0:return Q(1)
 a,b=Q(1),x
 for j in range(1,k):a,b=b,((2*j+1)*x*b-j*a)/(j+1)
 return b
def raw_at(x):return [plus(sc(C[l][j],lp(l,x)) for l in range(7)) for j in range(6)]
for n in (125,131):
 Old=pick(Path(f'ifleft74-loop/join0-{n}.csv')); P=pick(D/f'direct{n}.csv')
 for x,h,old in ((Q(0),'perpendicular',P),(Q(1),'parallel',Old),(Q(-1),'reverse',Old)):
  assert h in old
  common(raw_at(x),[div(a,(Q0,Q0)) for a in old[h]])
def leg_be(l,i,N):
 return sum(Q((-1)**(l+j)*comb(l,j)**2*comb(N-l,i-j),comb(N,i)) for j in range(max(0,i-(N-l)),min(l,i)+1))
def pm(a,b):
 N,M=len(a)-1,len(b)-1
 return [plus(sc(mul(a[i],b[k-i]),Q(comb(N,i)*comb(M,k-i),comb(N+M,k))) for i in range(max(0,k-M),min(N,k)+1)) for k in range(N+M+1)]
def triple(a,b,c):return pm(pm(a,b),c)
def pv(a,x):
 N=len(a)-1
 return plus(sc(q,comb(N,k)*x**k*(1-x)**(N-k)) for k,q in enumerate(a))
raw=[[pad(plus(sc(C[l][j],leg_be(l,k,6)) for l in range(7)),Q('1.001e-9')) for k in range(7)] for j in range(6)]
for x in (Q(0),Q(-1),Q(1),Q(1,3)):
 assert all(inter(v,pv(a,(1+x)/2)) for v,a in zip(raw_at(x),raw))
Z,K,S,M,U,T=raw;assert min(x[0] for x in Z)>Q('.9999') and max(x[1] for x in Z)<Q('1.0001')
Z3=triple(Z,Z,Z)
P1=triple(T,Z,Z);P2=triple(K,U,Z);P3=triple(S,M,Z);P4=triple(S,S,K)
F=[add(sub(sub(a,b),sc(c,2)),sc(d,2)) for a,b,c,d in zip(P1,P2,P3,P4)]
R=[div(p,z) for p,z in zip(F,Z3)]
nominal=(min(q[0] for q in R),max(q[1] for q in R))
full=pad(nominal,Q('.00115'));assert full[1]<0
sharp=pad(nominal,Q('1.18e-6'))
# Tail as in the earlier verifier, but now explicitly rigorous odd-score transport.
f=lambda l:Q(1,prod(range(1,2*l+2,2))**2)
e=2*5*f(2)**4/(1-2*3*f(1)**4)
eps=10*e/(1-e)
assert eps<Q('4e-8')
def outward(x,n=12):
 b=10**n;q=x[0]*b;r=x[1]*b
 l=q.numerator//q.denominator;h=-((-r.numerator)//r.denominator)
 def fmt(a):
  s='-' if a<0 else '';u,v=divmod(abs(a),b);return f'{s}{u}.{v:0{n}d}'
 return [fmt(l),fmt(h)]
rec={}
for x in [Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]:
 j=pr([pv(z,(1+x)/2) for z in raw])
 rec[str(x)]={'nominal':{k:outward(v) for k,v in j.items()},'true_log_s':outward(pad(j['log_s'],eps)),'true_mixed':outward(pad(j['log_kss'],Q('.00115')))}
assert Q(rec['-1']['true_log_s'][0])>Q(rec['0']['true_log_s'][1]) and Q(rec['0']['true_log_s'][0])>Q(rec['1']['true_log_s'][1])
d=json.load(open('ifleft74-loop/joined.json'));assert d['all_new_raw_6_jets_125_131']
result=dict(scope='restricted native 8-odd left closed cycle, source parallel p1, fixed radials at original verified quartet, all p2 imaginary axes including perpendicular, 66 left odds frozen',plateau='one full continuous relative angle cosine [-1,1], no full left or 168',all_raw_coefficient_intersections=True,independent_noncollinear_two_angle_perpendicular_checks=True,endpoint_old_aligned_checks=True,nominal_bernstein_ratio_interval=outward(nominal),physical_generic_continuum_interval=outward(full),physical_tighter_continuum_interval=outward(sharp),witnesses=rec,sha={p:sha256(Path(p).read_bytes()).hexdigest() for p in ['ifleft74-loop/joined.json','ifleft74-nonaxial/run.cpp','ifleft74-nonaxial/raw125.csv','ifleft74-nonaxial/raw131.csv','ifleft74-nonaxial/direct125.csv','ifleft74-nonaxial/direct131.csv']})
(D/'verified.json').write_text(json.dumps(result,indent=2)+'\n')
print('finite-Bernstein, physical generic, physical inherited:',outward(nominal),outward(full),outward(sharp))
for x,v in rec.items(): print(x,v['true_log_s'],v['nominal']['log_kss'])
