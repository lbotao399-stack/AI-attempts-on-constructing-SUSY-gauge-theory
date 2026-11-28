from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import factorial as f,prod,isqrt
import json,csv,sys,subprocess
native=Path('ifnative-a34/receipt.json');A=json.loads(native.read_text())
front=[(5,3,4,3),(5,3,6,3),(5,3,8,3),(9,3,4,3),(9,3,6,3),(9,3,8,3)]
assert A['backbone_joint_frontier']==[list(x) for x in front]
C=[(7,3,4,1),(7,3,8,1),(7,3,6,1)]
links=[((6,3,4,2),0,0,4,2),((8,3,4,2),0,3,4,2),((6,3,8,2),1,2,4,2),((8,3,8,2),1,5,4,2),((6,3,6,2),2,1,5,1),((8,3,6,2),2,4,5,1)]
for q,c,b,m,j in links:
 r=A['peel_factor_roster'][str(q)]
 assert r['primitive']==m
 vals=[(h,[tuple(x)for x in V])for h,V in r['evens'].values()]
 assert vals.count((7,[]))==j and (6,[C[c]]) in vals and (6,[front[b]]) in vals and len(vals)==j+2
# Prior actual native H6 certified bounds rounded outward. For higher modes,
# use factorial proof. Primitive S2 exp modes have b_l <= 1/(2l+1)!!.
def b(l):return Q(1,prod(range(1,2*l+2,2)))
def al(l):return Q('.043357') if l==1 else Q('.000946') if l==2 else b(l)**2
def sm(g):return sum(g(l)for l in range(1,8))+2*g(8)
def sup2(x):return Q(isqrt(x.numerator*10**56//x.denominator)+1,10**28)
def norm0(z):return max(abs(z[0]),abs(z[1]))
pb=lambda l:(2*l+1)*(al(l)*b(l))**2
pe=lambda l:(2*l+1)*al(l)*b(l)**2
eb=lambda l:(2*l+1)*b(l)
# Shared y angular covariance plus triple with its actual remaining g field.
L2=sm(pb);L2k=sup2(sm(lambda l:pb(l)*(77+l)**2))
sE=sm(eb);sEk=sm(lambda l:eb(l)*(7+l))
eT=L2+2*sm(pe)+sE*L2
ekT=sm(lambda l:pb(l)*(160+2*l))+2*sm(lambda l:pe(l)*(120+2*l))+sEk*L2+2*sE*sup2(L2)*L2k+78*eT
# full Haar fringe through two H6; include true radial normalized divisor derivative.
ef=sm(lambda l:(2*l+1)*al(l)**2);ekf=152*ef
# actual native cap anchor within r: total |log likelihood shift| <=8r and
# |score shift| <=24r. Haar cap mass common numerical unit, not dropped.
r=Q(1,25000);ec=8*r/(1-8*r);ekc=(1+ec)*24*r
items=[(eT,ekT)]*2+[(ef,ekf)]*3+[(ec,ekc)]*3
hi=prod(1+e for e,k in items);lo=prod(1-e for e,k in items)
deltaK=sum(k*hi/(1+e)for e,k in items)
assert 0<lo<1<hi and deltaK>0
# Finite radial polynomial arithmetic tails: at most 150 primitive scalar
# factors, scores ≤8, F relative <2.1e-22/k-tail <1.1e-20;
# all radial exp parameters <=5 and primitive sinh-series ratio starts 1/27!.
# Positive unnormalized radial derivative is needed before applying lo/hi
# to a global integral of K0. Base negative primitive score ≥ -47, each
# of 27 literal F7 factors contributes at least two; cap exp scores ≥0.
f7v=sum(Q(9**j,f(j)*f(j+1))for j in range(25));f7k=sum(Q(2*j*9**j,f(j)*f(j+1))for j in range(25))
assert f7k>2*f7v and 27*2>47
# Primitive H0/exp projections' actual negative score ≤1 each. These
# signs survive summation over intermediate radials. Angular heat errors
# are pointwise at the shared center level, integrated only after applying
# original physical partition and K0 positivity.
F0=Q(16**25,f(25)*f(26))/(1-Q(16,26*27))
F1=50*Q(16**25,f(25)*f(26))/(1-Q(16,25*27))
X0=150*Q(5**49,f(49))/(1-Q(5,50))
X1=150*49*Q(5**49,f(49))/(1-Q(5,49))
S0=Q(1,f(27))/(1-Q(1,28*29))
S1=Q(26,f(27))/(1-Q(1,27*29))
p0=300*(F0+X0+S0);p1=300*(F1+X1+S1)+2400*p0
assert p0<Q('1e-16') and p1<Q('1e-13')
ne=Q('1e-16');nk=Q('1e-13')
D=Path('ifnative-g7-joint')
inputs=[
 (Q(9,41),0,0,Q(40,41)), (Q(3,5),Q(4,5),0,0), (-Q(3,5),0,Q(4,5),0),
 (Q(5,13),0,0,Q(12,13)),(-Q(9,41),0,Q(40,41),0),(Q(3,5),Q(4,5),0,0)]
def read(s):return list(zip(*[iter(map(Q,s))]*2))
if len(sys.argv)==2:
 J=json.loads(sys.argv[1]);inputs=[tuple(map(Q,J[str(list(p))]))for p in front]
 assert len(J)==6 and all(len(x)==4 and sum(y*y for y in x)==1 for x in inputs)
 args=[str(x[0]) for x in inputs]
 assert all(abs(v.numerator)<2**63 and v.denominator<2**63 for v,*_ in inputs)
 raws=[read(subprocess.check_output([str(D/'solve'),f'native48_orbit_shell_sixth_4ax_input_{n}.txt',*args],text=True).strip().split(','))for n in (145,151)]
else:
 assert len(sys.argv)==1
 raws=[read(a)for a in csv.reader((D/'raw.csv').open())]
assert all(len(x)==4 and sum(y*y for y in x)==1 for x in inputs)
assert -Q(4,5)<=inputs[2][0]<=-Q(5,13)
z,k=[(max(x[0],y[0]),min(x[1],y[1]))for x,y in zip(*raws)]
assert 0<z[0]<z[1] and 0<k[0]<k[1]
zm=z[1]/(1-ne)
z=(z[0]-ne*zm,z[1]+ne*zm);k=(k[0]-nk*zm,k[1]+nk*zm)
Z=(z[0]*lo,z[1]*hi);K=(k[0]*lo-z[1]*deltaK,k[1]*hi+z[1]*deltaK)
assert K[0]>0
def fr(x):return str(x.numerator)+'/'+str(x.denominator)
def rat(x):return [fr(p)for p in x]
out=dict(scope='rigorous enclosure of full native G7 + all six physical fringe messages, all seven+six odds integrated, six actual frontier inputs only; not exact angular contraction or full A34',normalized_scale='raw divided by actual common left cap Haar volume cubed',boundary={str(list(x)):list(map(str,y))for x,y in zip(front,inputs)},surrogate_Z_K=[rat(z),rat(k)],true_Z_K_S_M=[rat(Z),rat(K),['0','0'],['0','0']],true_B=rat((K[0]/Z[1],K[1]/Z[0])),true_Z_K_S_M_approx=[list(map(float,c))for c in [Z,K]],native_partition_ratio_bounds=[float(lo),float(hi)],physical_ratio_derivative_upper=float(deltaK),individual_bound_legend=['native T','full Haar fringe','native narrow cap fringe'],individual_ratio_and_derivative=[list(map(float,w))for w in [(eT,ekT),(ef,ekf),(ec,ekc)]],remaining_full_A34=False,source_sha={str(p.relative_to(Path.cwd())if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest()for p in [Path(__file__),native,D/'solve.cpp',D/'raw.csv',Path('ifnative-g7-nonaxial/receipt.json'),Path('ifleft74-cycle4/budget.json')]})
print(json.dumps(out,indent=2))
