from pathlib import Path
from hashlib import sha256
import sys
for name,h in {
 'strict-fifth.log':'d2c0f7ac1380ffbc3e8aceae1f9c888d3eba24201feaea130e1b567a83055003',
 'actual_fifth_edge.npz':'95c8fd902eae046a426f0386b407bb1692f79b0af3fb3e1d6312f07803c8b57c',
 'certify_far.py':'07c2f98ba4b00c263d09a3511bc5d75d268b9720d16282f8d3ba2d7d7ceb60dc',
 'parent-partition.md':'2a104a1d9fa72812dd303507e8199fa9e9de28b31bd291a916d364e507bfd0cc',
 'parent-source-basis.md':'91955c0f45a285fd9028a7126268c3e4b090417d1a2f1e01d748ae083f23beff',
}.items():assert sha256(Path(name).read_bytes()).hexdigest()==h,name
s=Path('fourth_final.py').read_text()
exec(compile(s[:s.index('# Actual Wilson star center')],'<native fourth-star and parents>', 'exec'))
J=((3,4,3,3),1)
n=0
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  v={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  if J not in v:continue
  n+=1
  assert not v.intersection({e1,e10,g,H})
  assert not (v-{J}).intersection(nonflat)
  assert all(a!=0 or x[0]!=1 for x,a in v-{J})
assert n==6 and J[0][J[1]]%3==1
# Actual cleared-first-nonzero rooted parent tree in each native 3^4 block.
rock=set(product((-1,0,1),repeat=4)); tree=set();F0={}
for x in rock:
 for a in range(4):
  if x[a]!=1:
   y=list(x);y[a]+=1;y=tuple(y)
   F0[frozenset((x,y))]=sum(x0!=0 for j,x0 in enumerate(x)if j!=a)
 if any(x):
  j=next(j for j,a in enumerate(x)if a);y=list(x);y[j]=0;tree.add(frozenset((x,tuple(y))))
assert len(F0)==216 and len(tree)==80 and sum(v==0 for v in F0.values())==8
assert all(F0[ed]>0 for ed in F0.keys()-tree)
assert F('.139')**2>4*F(7,18)/81
assert 2*F('1.002')*F('1.456')*F('.139')+2*F('1.456')**2<F('4.65')
assert 48+(8*2+24*2*F('.139'))/(2*F('.47'))<73
# True star W angular brackets with f/g/h union E. The fourth J W is
# independent *only* before Pf, with exact axial strength 48.
exec(compile(s[s.index('assert 2*F(320,48)'):s.index("lam=F('44.9')")],'<actual normalized primitive and cap>', 'exec'))
assert tail<F('.048') and 1-tail**3>F('.99988')
scope=sys.argv[2] if len(sys.argv)>2 else 'union'
assert scope in ('union','all')
Dwall=F('.99988') if scope=='union' else F(1)
def bessel(n):
 a=F(24)**n/factorial(n);v=a
 for j in range(1,150):
  a*=F(576,j*(j+n));v+=a
 rr=F(576,150*(150+n))
 return v,v+a*rr/(1-rr)
assert bessel(2)[1]/bessel(1)[0]<F('.969')
lam=F('44.9');y=F(3,2)/lam;y2=F(15,4)/lam**2;y3=F(105,8)/lam**3
L2=y/8+3*F('.969')*(F(1,48)+(F(1,32)-F(1,48))*y/2)
L4=y2/64+10*y/256+15*(1-4*(1-F(3,64))/48)*(F(1,2304)+(F(1,1024)-F(1,2304))*y/2)
L6=105*(F(1,48**3)+(F(1,32**3)-F(1,48**3))*y/2)+7*y/8*F(15,32**2)+7*y2/64*F(3,32)+y3/512
M=[2*y/Dwall,L2/Dwall,L2/Dwall,F(3,48)*F('.969')]
M4=[4*y2/Dwall,L4/Dwall,L4/Dwall,F(15,48**2)]
M6=[8*y3/Dwall,L6/Dwall,L6/Dwall,F(105,48**3)]
h=2/(1-2*F('.04'));dc=h*F('.00158')**2
k=F('.05952')+dc
bb=[F('.00558'),F('.00634'),F('.00636'),F('.00559')]
tt=[F('.00459'),F('.00482'),F('.00483'),F('.00553')]
cross=[F('.00084'),F('.00097'),F('.00097'),F('.00026')]
bb=[v+F('.15')*h*x for x,v in zip(cross,bb)]
tt=[v+F('.11')*h*x for x,v in zip(cross,tt)]
ct=F('.01218')+dc
a=8*ct+8*k*k/(1-2*k);b=F('.0003')+8*dc
exec(compile(src[src.index('def expU(x):'):src.index("eps=F('.0002')")],'<exact directed exponential>', 'exec'))
Z=((1+F('.0039'))/(1-F('.0039')))**2
def cb(x):
 lo,hi=F(0),F(1)
 for j in range(70):
  m=(lo+hi)/2
  if m**3<x:lo=m
  else:hi=m
 return hi
eps=F('.0002');alpha=a+b*b/(4*eps)
C=(expU(4*alpha)-1)/4;C2=(expU(4*alpha)-1-4*alpha)/16;R=expU(4*eps)
S4=sum(map(rt,M4));S6=sum(map(cb,M6))
D=(1/expU(4*eps+alpha*sum(M)),R*(1+alpha*sum(M)+C2*S4*S4))
R2=[R*(v+alpha*rt(w)*S4+C2*cb(x)*S6**2)for v,w,x in zip(M,M4,M6)]
R4=R*(sum(M4)+C*4*sum(M6))
B=rt(sum(v*v for v in bb));T=rt(sum(v*v for v in tt))
de=sum(2*x*y*rt(w) for x,y,w in zip(bb,tt,R2))+4*B*T*k*rt(R4)/(1-2*k)
import sys
radius=F(sys.argv[1]) if len(sys.argv)>1 else F(0)
bw=73*radius
assert 0<=bw<F('.02')
D=D[0]*(1-bw),D[1]/(1-bw)
de=de/rt(1-bw,True)+F('4.65')*radius*rt(D[1])
exec(compile(src[src.index('uq=maxabs('):src.index("assert F('-2.8e-6')")],'<same body native raw receiver>', 'exec'))
exec(compile(s[s.index('def vair(v,e):'):s.index('if radius==0:')],'<actual native shared D centered variance>', 'exec'))

assert radius==F('.000022')
assert F('-3.407e-6')<lo<hi<F('-2.1718e-8') and hv<F('-9.7805e-8')
assert F('.05952')**2+F('.00158')**2<F('.060')**2
assert F('.05952')+F('.00158')<F('.062')
def pfr(c):
 ke=F('.01218')+2*c*c/(1-2*F('.062'))
 return ((1+2*ke)/(1-2*ke))**4
Bext=1/(1-2*bw)
bcap=Z*Bext*pfr(F('.060'))*tail
assert bcap**3<F('.00028')
print('actual true five-link matched parent E coverage lower',float(1-bcap**3))
# Old halo including J cap (2e-5) is contained in expanded support.
assert F('.01576')**2+F('.00026')**2<F('.016')**2
old=F('.00002')
pold=Z*Bext*pfr(F('.016'))*(F(2)/F('3.14159'))*old**3/3/mass0
print('true old cap conditional bound, actual weighted gain at least',float(pold),float(1/pold))
assert pold<1/F('1.105e12')
ni,ne=2176,1723;n=ni+ne;assert n==3899
pl=F('.98')*F('.99')*(F('.2')*(radius/n)**3)**n/F(20**7776*3**124416)
ri,re=F('.001'),F('.04')
obj=73*(radius+ni*ri)+66*ne*re
e=-(-obj.numerator//obj.denominator)
pu=2*Z*3**e*(2**n*radius**(3*n)/factorial(3*n))/((F('.99')**2/3)**n*ri**(3*ni)*re**(3*ne))
def ten(v):
 lo,hi=0,300000
 while hi-lo>1:
  m=(lo+hi)//2
  if v>F(1,10**m):hi=m
  else:lo=m
 return hi
print('true absolute whole-C weight bracket (only E branch)',ten(pl),ten(pu)-1)
if '--receipt' in sys.argv:
 import json
 B=1<<160
 def dl(v):return F(v.numerator*B//v.denominator,B)
 def du(v):return -dl(-v)
 def fmt(v):return [str(dl(v[0])),str(du(v[1]))]
 out=dict(scope='five original all-axis physical links; E requires at least one f,g,h outside BOTH .08 polar caps' if scope=='union' else 'five native full SU2, no shell selection',radius=str(radius),
  raw_units='one true native Dstar (original e1 anchor times native W on declared support)',M_center='84/125',
  raw={name:fmt(q)for name,q in dict(D=D,**raw).items()},z0_centered_variance={name:fmt(q)for name,q in dict(M=vm,N=vn).items()},
  G4_raw_rectangle=fmt((lo,hi)),G4_joint_variance=fmt((lv,hv)),matched_actual_coverage_E_lower=str(dl(1-bcap**3)),
  actual_old_halo_mass_ratio_upper=str(du(pold)),complement_E_absolute_exponents=[ten(pl),ten(pu)-1])
 Path('five-'+scope+'.json').write_text(json.dumps(out,indent=2)+'\n')
