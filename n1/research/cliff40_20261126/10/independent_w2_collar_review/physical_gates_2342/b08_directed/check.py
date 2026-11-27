from ising_interval import *
from pathlib import Path
from itertools import product
import json,hashlib
p=Path(__file__).parent
pins={'native.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2',
      'ising.json':'2b6612f970e0a22bb2ed48cb394a65012cd16595132cb183cda79cac9b2c8b94'}
for name,dig in pins.items():
 assert hashlib.sha256((p/name).read_bytes()).hexdigest()==dig
case=json.loads((p/'native.json').read_text())
N=36; cost=N**3; K=Fraction(case['action_Sg'])+N*cost//2
M=Orbit([0]*N,[cost//2]*N,'4',K=K); d=M.I
def pat(negs,n=N): return tuple((i,-1 if i in negs else 1) for i in range(n))
A,B=pat((11,13)),pat((21,23))
SA=Fraction(case['action_Sg'])+4*cost
assert M.verify_energy(A,SA)==M.verify_energy(B,SA)
za,zb=M.z(pins=A),M.z(pins=B)
assert za.lo<=zb.hi and zb.lo<=za.hi
try:
 M.verify_energy(A,SA+1)
 raise AssertionError('wrong native energy passed')
except ValueError as e:
 assert 'off-model' in str(e)
try:
 M.moment((0,1,2,3,4))
 raise AssertionError('unsupported quintic')
except ValueError as e:
 assert 'off-model' in str(e)

def ae(t,a):
 return ((a**(35-t)-a**(t-1))/(2*(1+a**36)),(a**(35-t)+a**(t-1))/(2*(1+a**36)))
def rows(m):
 a=1+m;q=Fraction(16,25); k=Fraction(4)
 a0,a1=ae(11,a);b0,b1=ae(12,a);c0,c1=ae(13,a)
 t1=2*q*(c1+a1);t2=-2*q*(c0+a0)
 return dict(c1=(((),4*q*b0),((0,12),4*k*b0)),c2=(((),-4*q*b1),((0,12),4*k*b1)),
             tau1=(((),t1),),tau2=(((),t2),),
             s1=(((),-t1),((0,13),2*k*c1),((0,11),-2*k*a1)),
             s2=(((),-t2),((0,13),2*k*c0),((0,11),-2*k*a0)))
def pd(api,marks,sectors=None):
 D=api.I
 z={k:api.polynomial(v,sectors) for k,v in marks.items()}
 a,b,c,e,f,g=(z[k] for k in ('c1','c2','tau1','tau2','s1','s2'))
 return (D.sub(D.mul(g,c),D.mul(f,e)),D.sub(D.mul(a,e),D.mul(b,c)))
def encloses(i,x):
 o=d.interval(x);return i.lo<=o.lo and i.hi>=o.hi
out=[]
for mrow in case['endpoints']:
 m=Fraction(mrow['m']); ips=rows(m)
 raw=[Fraction(i) for i in mrow['physical_marks_exact']]
 assert all(encloses(M.polynomial(l,[B]),x) for l,x in zip(ips.values(),raw))
 P,D= pd(M,ips)
 PA,DA=pd(M,ips,[A]);PB,DB=pd(M,ips,[B]);PAB,DAB=pd(M,ips,[A,B])
 assert PAB.contains_zero() and DAB.hi<-8 and D.hi<-8
 assert max(abs(PAB.lo),abs(PAB.hi))<Decimal('1e-61')
 if m:
  assert (P.lo>0 and PA.hi<0 and PB.lo>0) if m<0 else (P.hi<0 and PA.lo>0 and PB.hi<0)
  assert encloses(PB,Fraction(mrow['conditional_B_exact']))
  assert encloses(PA,-Fraction(mrow['conditional_B_exact']))
 else:
  assert P.contains_zero() and PA.contains_zero() and PB.contains_zero()
 out.append(dict(m=str(m),full_P=P.wire(),full_D=D.wire(),pair_P=PAB.wire(),pair_D=DAB.wire(),
  endpoints_only=[PA.wire(),PB.wire()],full_payload=M.payload(ips,'conditional_marks')))
# Generic independent enumeration uses numerical kernels from the interval primitive
# but genuinely different enumerator, incl signed quartic and interval H,J.
G=Orbit([Fraction(1,3), ['-0.31','-0.30'], '0.14', '0.2', '-0.6'],
        [['-0.021','-0.020'], '0.57', '0', '-0.1','1'],'3.8',K='2.5')
for ids in [(),(0,),(1,4),(1,2,3,4)]:
 E=G.I; num=E.zero;den=E.zero
 for S in product((1,-1),repeat=G.N):
  a=E.one
  for t,x in enumerate(S): a=E.mul(a,G.T[t][0 if x==1 else 1][0 if S[(t+1)%G.N]==1 else 1])
  den=E.add(den,a);num=E.add(num,E.neg(a) if sum(S[i]==-1 for i in ids)%2 else a)
 x=E.div(num,den); y=G.moment(ids)
 assert x.lo<=y.hi and y.lo<=x.hi
cof=M.payload({'mark':[((),'-2')]},'undivided_cofactors',pf=0)
assert Decimal(cof['values']['mark'][1])<0
assert all(Decimal(k)==0 for k in cof['scaled_signed_partition'])
neg=M.payload({'mark':[((),1)]},'pf_times_normalized',pf=['-3','-2'])
assert Decimal(neg['values']['mark'][1])<0
assert Decimal(neg['scaled_signed_partition'][1])<0
try:
 M.payload({'mark':[((),1)]},'pf_times_normalized',pf=['-1','1'])
 raise AssertionError('unoriented Pf divided elsewhere')
except ValueError as x: assert 'undivided' in str(x)
# Independent exact negative-control: nearest-neighbor literal action fit does
# not explain an added non-nearest sigma0*sigma2 interaction.
Q=Orbit([0]*5,[0]*5,'4',K=0)
try:
 Q.verify_energy(pat((),5),'-1')
 raise AssertionError('off-model next-nearest accepted')
except ValueError as x: assert 'off-model' in str(x)
print(json.dumps(dict(case='true N36 mixed field, original beta_W literal 4',
 original_H_sum=[0]*N,original_J_sum=[cost//2]*N,exact_K=str(K),
 scale=M.payload({'a':[((),1)]},'conditional_marks'),rows=out,
 tests='strict physical signs, zero-containing same-action pair, degree/factorization controls; signed cofactor and Pf controls',
 generic_periodic_enumeration_controls=4),indent=2,sort_keys=True))
