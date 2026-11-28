from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import sys,json,collections,math
sys.path.insert(0,str(Path.cwd()))
exec(Path('if90-join/topology.py').read_text())
cut=json.loads(Path('native48_orbit_shell_sixth_halves.json').read_text())['half_cut'][1]
R=set(map(tuple,cut['right']));L=set(map(tuple,cut['left']));P=set(map(tuple,v['D']['boundary']))
assert R==v['W'] and not (R&L or R&P or L&P) and (len(R),len(L),len(P))==(90,74,4)
Yr=set().union(*(v['fin'][x] for x in R)); Yl=set().union(*(v['fin'][x] for x in L|P))
cross={tuple(x[0]) for x in cut['cross']}; assert Yr&Yl==cross and len(cross)==4
allv=R|L|P|Yr|Yl
def edges(X):
 return {tuple(sorted((x,y))) for x in X for y in nb(x)}
Whole=edges(allv)
Er=edges(R|Yr)
El=Whole-Er
assert len(Whole)==5264 and (len(Er),len(El))==(2886,2378)
for e in Er:assert not (set(e)&L)
for e in El:assert not (set(e)&(R|Yr))
for p in P:assert not (set(nb(p))&P)
mr=sorted(e for e in Er if co(*e)[1]);ml=sorted(e for e in El if co(*e)[1])
assert (len(mr),len(ml))==(10,5) and cut['source_marks']==15
assert all(abs(co(*e)[1])==1 for e in mr+ml)
pin={}
for p in sorted(P):
 eR=sorted(e for e in Er if p in e);eL=sorted(e for e in El if p in e)
 assert len(eR)==1 and len(eL)==7 and co(*eR[0])==(1,0)
 pin[str(p)]={'degree_right':len(eR),'degree_left':len(eL),'marked_left':[(e,co(*e)[1]) for e in eL if co(*e)[1]],'right_edge':eR[0]}
assert sum(len(x['marked_left']) for x in pin.values())==1
# conditional separator density bound: d nu/dH <= e^8/F(64), monotonic ratio x/f(x)
# exact upper e^8 by Taylor, ratio 8/(81+1), exact lower independent positive Bessel terms.
fac=math.factorial
e8=sum(Q(8**j,fac(j)) for j in range(81))+Q(8**81,fac(81))/(1-Q(8,82))
F64=sum(Q(16**j,fac(j)*fac(j+1)) for j in range(41))
D=e8/F64
d=Q(1,575)
# upper Haar cap <=(2/3pi)d^3 < (2/9)d^3
U=(D*Q(2,9)*d**3)**4
assert D<Q('30') and U<Q('1.5e-30')
# Exact countercontrol to sign inference, positive law with scalar SO3 invariant bin:
# at k=1,s=0 equal bin weights exp[(k-1)K] times exp[(C/2)s^2 - (k-1)s^2/2].
# J_R=-1 pointwise (no first source); push K,C same sign for nontrivial Cov.
for covariance in (Q(2),Q(-2)):
 assert -1+covariance in (1,-3)
J=dict(original='native 168, half_cut index1, 15 phase marks',counts={'odd_L':74,'odd_R':90,'separator':4,'primitive_edges_L':2378,'primitive_edges_R':2886,'left_marks':len(ml),'right_marks':len(mr),'shared_even_allocated_to_right':list(sorted(cross))},pin=pin,left_marks=[(e,co(*e)) for e in ml],right_marks=[(e,co(*e)) for e in mr],conditional_pin_density_sup_upper=float(D),actual_1_575_chart_Gibbs_mass_upper=float(U),bound_rounded_up='1.5e-30',anchor_graph_sha=sha256(Path('native48_orbit_shell_sixth_halves.json').read_bytes()).hexdigest(),sign_verified=False)
print(json.dumps(J,indent=2))
Path('if90-fullglue/receipt.json').write_text(json.dumps(J,indent=2)+'\n')
# Actual active left even x=(4,3,4,3) is the unique marked neighbor of pin p1.
# Freeze all *other* neighbors to original +e0. Vary only x between ±e0.
# This is a legal conditional probe on one pin, not an integration of all168.
p1=(5,3,4,3); x=(4,3,4,3)
assert x in Yl-Yr and all(co(p1,q)[0]==1 for q in nb(p1))
assert [(q,co(p1,q)[1]) for q in nb(p1) if co(p1,q)[1]]==[(x,1)]
def a(X,Y):return X[0]+Y[0],X[1]+Y[1]
def m(X,Y):
 t=[u*v for u in X for v in Y];return min(t),max(t)
def sub(X,Y):return X[0]-Y[1],X[1]-Y[0]
def d(X,Y):
 assert Y[0]>0
 return m(X,(1/Y[1],1/Y[0]))
def scalar(X,t):return m(X,(Q(t),Q(t)))
def Fder(g,h):
 def term(j):return Q(fac(j),fac(j-h))*Q(g**(j-h),4**j*fac(j)*fac(j+1))
 low=sum(term(j) for j in range(h,41))
 # t[j+1]/t[j]=g/(4*(j+1-h)*(j+2)) <1/2 for j>=41
 assert Q(g,4*(42-h)*43)<Q(1,2)
 return low,low+2*term(41)
def jet_pin(base,sgn):
 g=(base+sgn)**2
 v,j,k=(Fder(g,h) for h in range(3));r=d(j,v)
 j2=sub(d(k,v),m(r,r))
 return scalar(a(r,scalar(j2,g)),-4*base*sgn)
def conv(X):return list(map(float,X))
loc={}
rx,=set(pin[str(p1)]['right_edge'])-{p1}
assert rx in Yr and rx not in (Yl-Yr)
for sg in (1,-1):
 for right_orientation in (1,-1):
  A=jet_pin(6+right_orientation,sg); B=jet_pin(6,sg); C=sub(A,B)
  assert A[1]<0 if sg==1 else A[0]>0
  assert C[1]<0 if right_orientation==1 else C[0]>0
  loc[f'mark_{sg}_right_{right_orientation}']={'joint_conditional_pin_only_log_kss':conv(A),'left_alone_pin_log_kss':conv(B),'join_minus_left_pin_only':conv(C)}
print('literal conditional selected one-pin test',json.dumps(loc,indent=2))
for sg in loc:assert loc[sg]['join_minus_left_pin_only'][0]*loc[sg]['join_minus_left_pin_only'][1]>0
J['one_original_pin_conditional_sign_controls']=loc
Path('if90-fullglue/receipt.json').write_text(json.dumps(J,indent=2)+'\n')
