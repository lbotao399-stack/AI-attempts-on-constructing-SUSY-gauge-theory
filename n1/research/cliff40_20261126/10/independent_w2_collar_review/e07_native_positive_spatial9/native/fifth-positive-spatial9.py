from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
from scipy.optimize import linprog
import numpy as np,json
D=Path('fifth-spatial8-moments.py')
assert sha256(D.read_bytes()).hexdigest()=='84d1d12d2506ffaf2510816f38139ea5c4d210c4799650d06599827474c65846'
t=D.read_text()
exec(compile(t[:t.index('B=[list(map(F,v))')],str(D),'exec'),globals())
Z0=outer(unity,unity,unity,0,0)
P=[Z0]+Phi
assert Z0.l>0
def quat(a,b,c):
 v=(a,b,c);u=sum(x*x for x in v)
 Q=((1-u)/(1+u),)+tuple(2*x/(1+u) for x in v)
 assert sum(x*x for x in Q)==1
 return Q
az=[F(j,16) for j in (-5,-2,-1,0,1,2,5)]
tr=[F(j,16) for j in (1,2,3,5)]
qset=[quat(a,b,0) for a,b in product(az,tr)]
sset=[quat(a,0,b) for a,b in product(az,tr)]
wset=[quat(a,b,b/2) for a,b in product(az,tr)]
def fun(q,s,w):
 x,a=q[:2];y,b=s[:2];z,c=w[:2]
 r=x*(1-x*x)
 return [F(1)]+[r*k for k in (1,x*x,a*a,y*y,b*b,z*z,c*c,z*c)]
deck=list(product(qset,sset,wset));Y=[fun(*r) for r in deck]
# Solve normalized bare-mass moments. The optimizer only proposes the geometry;
# all accepted weights are subsequently checked using exact rational arithmetic.
Yn=np.array(Y,dtype=float).T
target=np.array([float(((z.l+z.h)/2)/((Z0.l+Z0.h)/2)) for z in P])
gen=np.random.Generator(np.random.PCG64(14507));obj=gen.uniform(-1,1,len(deck))
R=linprog(obj,A_eq=Yn,b_eq=target,bounds=(0,None),method='highs')
assert R.success
J=list(map(int,np.where(R.x>1e-11)[0]));assert len(J)==len(P)==9
B=[list(y) for y in zip(*(Y[j] for j in J))]
Bi=inverse(B)
weights=[sum((I(f)*m for f,m in zip(row,P)),I(0)) for row in Bi]
assert min(w.l for w in weights)>0
for row,p in zip(B,P):
 L=sum((I(a)*v for a,v in zip(row,weights)),I(0))
 assert L.l<=p.l<=p.h<=L.h
inv=max(sum(map(abs,r)) for r in Bi);base=max(sum(map(abs,r)) for r in B)
a=F(49,625);b=F(9,25);Rmom=moment(32,1,0)+I(-1)*moment(32,3,0)
def hidden(q,s,w):return I((1-x*x)*q[0]*(1-q[0]**2)*(w[0]**2-a)*(w[0]**2-b))*Rmom
ctrl=sum((W*hidden(*deck[i]) for W,i in zip(weights,J)),I(0));T=I(*N['full_native_wilson_marked_polynomial_null_mode_integral_raw_exact'])
diff=ctrl+I(-1)*T
def enc(t):return [str(t.l),str(t.h)]
def fl(t):return [float(t.l),float(t.h)]
print(json.dumps(dict(status='POSITIVE_NATIVE_SHARED_WILSON_RANK8_PLUS_CONSTANT_QUADRATURE',
 h0_exact=str(x),candidate_deck_size=len(deck),support_count=len(J),indices=J,
 native_bare_mass_exact=enc(Z0),native_bare_mass_display=fl(Z0),all_weights_strict_positive=True,
 weights_total_abs_upper=float(sum(w.h for w in weights)),condition_inf_display=float(inv*base),
 positive_raw_weights_exact=list(map(enc,weights)),positive_raw_weights_display=list(map(fl,weights)),
 spatial_node_quaternions_exact=[[[str(v) for v in q] for q in deck[i]] for i in J],
 exact_basis_row_moment_relations_confirmed=9,
 omitted_mode_discrepancy_display=fl(diff),positive_rule_not_certifying_full_mark=True)))
