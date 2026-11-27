from pathlib import Path
import hashlib,json
from decimal import Decimal
from fractions import Fraction as F
from ising_interval import Orbit
from aggregate import Gate,Piece,Contract,ROWS
p=Path(__file__).parent
pins={'ising_interval.py':'bdbf1202503f79e93262e04607197531a315fb054a51f49e17cf34f38a7e119c',
      'directed.json':'153730357d359f926dcdabc72f35d8560285d832055adb7b9438fa0f915579fe',
      'pair.json':'c80498c5c527779c25ebeb4bb8d55840c9d5361287b77e3bcb793020528fdf9b'}
for f,h in pins.items(): assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h
N=36; M=Orbit([0]*N,[23328]*N,'4',K=F(8771328,5)+N*23328); d=M.I
h=F(1,20155392); B=(-h,h)
L=Contract('N36 AP periodic gauge theta=0',F(4),'original full chi,t=12,U/RU center-cut',B,'fixed_bare_beta','common_native_R_symmetric_positive_reference')
G=Gate(d,L)
C11,C12,C13=[M.moment((0,j)) for j in (11,12,13)]
pt=d.point
def pw(x,k):
 r=pt(1)
 for j in range(k): r=d.mul(r,x)
 return r
def phase(a,t):
 left=pw(a,35-t);right=pw(a,t-1);den=d.mul(pt(2),d.add(pt(1),pw(a,36)))
 return d.div(d.sub(left,right),den),d.div(d.add(left,right),den)
def blocks(m,unit=False):
 a=d.add(pt(1),d.interval(m));u0,u1=phase(a,11);v0,v1=phase(a,12);w0,w1=phase(a,13)
 C=(pt(1),pt(1),pt(1)) if unit else (C11,C12,C13)
 Em=pt(F(16,25));Mm=pt(4)
 ca=d.mul(Mm,C[1]);mag0=d.mul(pt(4),d.mul(ca,v0));mag1=d.mul(pt(4),d.mul(ca,v1))
 elec0=d.mul(pt(4),d.mul(Em,v0));elec1=d.mul(pt(4),d.mul(Em,v1))
 T1=d.mul(pt(2),d.mul(Em,d.add(w1,u1)));T2=d.mul(pt(-2),d.mul(Em,d.add(w0,u0)))
 R1=d.mul(pt(8),d.sub(d.mul(C[2],w1),d.mul(C[0],u1)))
 R2=d.mul(pt(8),d.sub(d.mul(C[2],w0),d.mul(C[0],u0)))
 return dict(zip(ROWS,(d.add(mag0,elec0),d.sub(mag1,elec1),T1,T2,d.sub(R1,T1),d.sub(R2,T2)))),dict(zip(ROWS,(mag0,mag1,d.zero,d.zero,R1,R2)))
mass={'lo':(-h,-h),'hi':(h,h),'tube':B}
# Smooth symmetric original center weights and signed Pf factors are common and positive,
# so all raw columns may be divided by that SAME common factor in this 2-orbit fixture.
def inputs(ratio=1,zB=1,flip_raw=False):
 out={}
 for a,m in mass.items():
  x,y=blocks(m)
  if flip_raw:y={k:d.neg(v) for k,v in y.items()}
  out[a]=[Piece('U',L,a,m,pt(1),pt(1),x),Piece('RU',L,a,m,d.interval(ratio),pt(zB),y)]
 return out
real,bad=G.certify(inputs(),F(9,2))
assert bad==[]
uncertain,bad=G.certify(inputs(['0.999','1.001']),F(4))
assert bad==[]
for s,m0 in [('lo',-h),('hi',h)]:
 regular,reflected=blocks((m0,m0),unit=True)
 j=0 if s=='lo' else 2
 rr=json.loads((p/'pair.json').read_text())['rows'][j]['ref_raw_mark_fractions']
 for k,v in zip(ROWS,rr):
  y=d.interval(F(v)); z=reflected[k]
  assert z.lo<=y.lo<=z.hi and z.lo<=y.hi<=z.hi
# Signed partition cancellation (negative-Pf representation with matching signed rows).
zz,zb=G.certify(inputs(1,-1,True),F(9,2))
assert 'SIGNED_PARTITION' in zb and zz['tube']['P'] is None
# Endpoints do not substitute for a D-safe tube: preserve all endpoint inputs,
# but enter bona-fide wider enclosure for whole-interval rows.
wide=inputs();t=wide['tube'][0]
t.marks['c2']=d.interval([-20,20])
_,zb=G.certify(wide,F(9,2))
assert zb==['CONNECTED_D_TUBE']
# A second independent sign regression: both componentwise P are positive,
# combined signed raw P is negative from cross terms. Algebra fixture ONLY.
def fake(key,tau,s):
 data=[1,1,*tau,*s]
 return Piece(key,L,'lo',(-h,-h),pt(1),pt(1),dict(zip(ROWS,map(pt,data))))
a=fake('a',(1,0),(0,1));b=fake('b',(0,1),(-1,-4))
assert G.combine([a])['P'].lo>0 and G.combine([b])['P'].lo>0 and G.combine([a,b])['P'].hi<0
# Verify exponent-anchor and group-count import with signed cofactors.
scaled=dict(representation='undivided_cofactors',scaled_signed_partition=['-2','-2'],
            common_exp_factor_exponent=['3','3'],full_Haar_group_count=4,
            scaled_weighted_mark_numerators={r:['5','5'] for r in ROWS})
factor,signed_z,cof=G.unscale_input(scaled,2,3)
assert factor.lo<=Decimal('0.5')<=factor.hi and signed_z.hi<0 and all(x.lo>0 for x in cof.values())
# Reject a guessed physical beta0/heterogeneous law.
from dataclasses import replace
x=inputs()['lo'];x[-1]=replace(x[-1],contract=replace(L,beta_W=F(8)))
try:
 G.combine(x)
 raise AssertionError('altered beta admitted')
except ValueError as e: assert 'mixed' in str(e)
def wire(o):
 return {s:{k:x[k].wire() if x[k] is not None else None for k in ('z','P_raw','D_raw','P','D')} for s,x in o.items()}
print(json.dumps(dict(scope='two distinct actual native center orbits, finite chosen equal counting only; not ambient Haar or beta0',pins=pins,
 native_equal_weight=wire(real),outer_ratio_interval_test=wire(uncertain),negative_tests=['unsigned componentwise sign not sufficient','unknown signed Z refused','wide connected D tube refused','coupling mismatch refused']),indent=2))
