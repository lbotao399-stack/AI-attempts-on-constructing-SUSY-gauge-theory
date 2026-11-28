from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from collections import Counter
import json
# Existing literal geometry and already signed b/x chart.
src='e07_kl_two_source_link_holdout.py'; scope={}
exec(Path(src).read_text().split("base='e07_kl_b_extended")[0],scope)
G=scope['G']; b,c,q,zx=(scope[i] for i in ('b','c','q','xx')); A=G['active']; Q=G['Q']; tree=G['tree']
W=scope['word']; pl=scope['plane']; P=G['pla']; B0=scope['B0']
rest=set(G['all_edges'])-set(tree)-A
ordinary=rest-Q-{b,zx}
assert len(rest)==3883 and len(ordinary)==3054 and len(Q)==827 and c in ordinary
# Native C enters via the two signed time-difference profiles. Count
# duplicated F terms by their actual profile, not only unique leaves.
Creads=Counter(); Bread=Counter(); Tre=Counter()
for t in (2,3):
 for xyz in product(range(6),repeat=3):
  Tre[((t,*xyz),0)]+=1
  for i,j in combinations(range(4),2):
   p=pl(i,j)
   for tau in (t,t+1):
    for u in range(4):
     word=W((tau,*xyz),p[u:]+p[:u]);assert len(set(word))==4
     Creads.update(word)
for i,j in combinations(range(1,4),2):
 p=pl(i,j)
 for u in range(4):
  Bread.update(W((0,0,0,0),p[u:]+p[:u]))
assert set(Bread)==B0
assert not ((set(Creads)|set(Tre)|set(Bread)) & Q)
assert q not in Creads and q not in Bread and q not in Tre
assert not (set(Tre)&ordinary) and set(Tre)<=set(tree)
qfaces={w for *_,w in P if q in w}; cfaces={w for *_,w in P if c in w}
assert len(qfaces)==len(cfaces)==6 and len(qfaces&cfaces)==1
assert set(next(iter(qfaces&cfaces)))=={q,b,c,((5,0,0,1),0)}
# For one physical move, direct source C is a sum of literal once-read
# quaternion leaves. Transported entries may additionally have two
# native adjoint factors, each rate <=2; at most 96 affected terms
# (2 source slots x 6 planes x 8 leaves of the temporal difference)
# if the physical coordinate is the one temporal transporter.
# Rate squared <=(1+2+2)^2=25 on genuine products, factor <=1
# from half-curvature, Clifford F-norm and original time half.
# 32 cushion charges all such terms; 8 ordinary once-read terms.
Sder=lambda z:F(8*Bread[z])
Cder=lambda z:F(8*Creads[z]+32*96*Tre[z])
base='e07_kl_two_source_link_holdout.json'; B=json.loads(Path(base).read_text())['directed']
read=lambda k:F(B[k]); oldN=read('same_native_ratio_upper')
assert oldN<0
I,J,C,h=F(22),F(24),F('26.06633'),scope['X']['h']
rq=F('2e-10'); rmax=F('8e-11')
assert F('.01')+max(rmax,rq,read('b_chord_high'),read('x_chord_high'))<F('.01001')
# Uniform whole operator inverse: all ordinary+quiet changes in global
# link family use 20*max radii, covering the induced q via c.
assert I/(1-I*(20*max(rq,rmax)+4*read('b_chord_high')+2*read('x_chord_high')))<J
# In mass interval S bound original fixed B0 plus literal stabilities.
R0=F('.001')+sum(Sder(z) for z in ordinary)*rmax
counts=Counter(); DS=F(0); NS=F(0); logs=F(0); allraw={}
def bounds(z,r):
 a=r/2; lower=1-r*r/4
 assert 0<a<r
 theta=r/lower
 m=F(3,5)*(r**5-a**5)/(r**3-a**3)/lower**3
 # c is the only ordinary coordinate moving the genuine dependent q;
 # actual ten nonmarked plaquettes plus two AP rank-eight updates.
 k=2 if z==c else 1
 d1,d2,rk,W1,W2=2*k,4*k,8*k,80 if k==2 else 48,80 if k==2 else 48
 cl,sl=Cder(z),Sder(z)
 # Derivatives of BOTH physical source arms and original Green:
 # G'=-G D'G; G''=2 G D'G D'G-G D''G.
 g0=2*C*J*R0
 g1=2*(cl*J*R0+C*J**2*d1*R0+C*J*sl)
 g2=2*(cl*J*R0+C*J*sl+2*cl*J**2*d1*R0+2*cl*J*sl+
       2*C*J**2*d1*sl+C*(2*J**3*d1*d1+J**2*d2)*R0)
 L1=F(rk,2)*J*d1+W1
 L2=F(rk,2)*(J*d2+(J*d1)**2)+W2
 E=1/(1-L1*theta)
 d=E*(L2+L1*L1)*m/2
 n=h*E*(g2+2*L1*g1+(L2+L1*L1)*g0)*m/2
 gain=(r**3*(1-r*r/4)-a**3)/F('1e-20')**3
 assert gain>1
 return d,n,gain
for z in sorted(ordinary):
 if z==c: group='dependent marked c'; radius=F('3e-11')
 elif z in Bread: group='magnetic B0'; radius=F('3e-11')
 elif z in Tre: group='temporal transporter'; radius=F('6e-11')
 else: group='other busy'; radius=rmax
 d,n,gain=bounds(z,radius)
 counts[group]+=1; DS+=d; NS+=n
 if group not in allraw:allraw[group]=[F(0),F(0),gain,radius]
 allraw[group][0]+=d; allraw[group][1]+=n
 assert allraw[group][2]==gain
# Exact nested product/reference comparison. First raw derivative
# cancels conditional on all other actual fields, then telescope,
# paying move-dependent positive D everywhere.
TS=NS/(1-DS)
assert 0<DS<F('.01')
actual=(oldN+TS)*(1-DS)
assert actual<0
Dlo=read('D_raw_lower')*(1-DS); rawhi=actual*Dlo
# Every other busy coordinate is an annulus disjoint from old tiny cap,
# with unchanged full b/x/quiet. Quantitative same-reference D comparison.
bprev='e07_kl_b_extended_holdout.json'; bp=json.loads(Path(bprev).read_text())['directed']
Doldhi=F(bp['D_raw_upper'])/(1-read('x_D_error'))
assert Dlo/Doldhi>F('.99')
exponent=0
for key,(d,n,gain,radius) in allraw.items():
 p10=len(str(gain.numerator//gain.denominator))-1
 assert gain>10**p10
 exponent+=counts[key]*p10
 print(key,counts[key], 'angle chord shell',[float(radius/2),float(radius)],'N',float(n),'D',float(d),'Haar gain per edge >1e',p10)
# Conservative absolute geometric (not full AP probability) estimate.
hg=lambda a,b:(b**3*(1-b*b/4)-a**3)*F(7,33)
assert hg(F('1.95e-9'),F('2e-8'))>F('1e-24')
assert hg(F('1e-9'),F('1e-8'))>F('1e-25') and hg(F(0),rq)>F('1e-30')
assert hg(rmax/2,rmax)>F('1e-32') and hg(F('1.5e-11'),F('3e-11'))>F('1e-33')
geom_exp=24+25+30*len(Q)+32*counts['other busy']+33*(counts['magnetic B0']+counts['dependent marked c'])
assert geom_exp==122599
print('absolute outer geometric Haar lower >10^-',geom_exp)
print('native actual same-D ratio/raw upper',float(actual),float(rawhi),'D gain >1e',exponent-1)
print('raw numerator transport',float(TS),'positive D overlap',float(DS))
deps=[src,base,bprev,'e07_kl_b_annulus_sparse_native_curvature.py','e07_kl_mass_outer_quiet_even_collar.py']
vals=dict(raw_N_upper_per_bx_and_outer_Haar=rawhi,same_D_ratio_upper=actual,D_raw_lower=Dlo,busy_N_error=TS,busy_D_error=DS)
Path('e07_kl_all_busy_outer_product.json').write_text(json.dumps(dict(scope='actual native C14 b/x and every other busy original exterior coordinate angular shell, quiet all varied in old cap, all target masses; no ambient',
 counts=counts, D_gain_exponent=exponent-1,geometric_haar_lower_pow10=geom_exp,
 groups={k:{v:str(w)for v,w in zip(('D_pad','N_pad','Haar_gain_per_link','outer_chord'),x)}for k,x in allraw.items()},
 directed={k:str(v)for k,v in vals.items()},input_sha256={p:sha256(Path(p).read_bytes()).hexdigest()for p in deps}),indent=2))
