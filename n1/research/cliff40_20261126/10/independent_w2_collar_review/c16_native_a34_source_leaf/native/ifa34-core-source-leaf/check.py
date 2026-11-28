from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial as fac
import json,csv,sys,subprocess
native=Path('ifnative-a34/check.py');s=native.read_text()
exec(s[:s.index('# Load only')])
from fractions import Fraction as Q
from math import factorial as fac
D=Path('ifa34-core-source-leaf')
Y=(6,3,6,4);X=(5,3,6,3);C=(7,3,6,5);ev=(5,3,6,4)
L={q for q,ss in facA.items()if Y in ss}
assert len(L)==8
for t,e in L:
 ss=facA[t,e]
 if t=='bond':
  assert ss=={Y} and co(*e)==(1,0)
 else:
  assert all(co(e,x)==(1,0) for x in ss)
  ar=mm([co(e,x)for x in nb(e)if x not in ss])
  assert ar==[6,-1,1] if e==ev else ar==[8-len(ss),0,0]
assert facA['even',ev]=={X,Y}
assert {e for t,e in L if t=='even'}=={ev,(6,2,6,4),(6,3,6,5)}
assert facA['even',(6,3,6,5)]=={Y,C}
assert len([1 for t,e in L if t=='bond'])==5
# Degree proof for all six raw jets: 48+24+24+24, including source
# factors that add one/two physical degrees against F' / F'' drops.
assert 120<=2*145-1
for j in range(3):
 fe=Q(16**25,fac(25-j)*fac(26)*64**j)/(1-Q(16,(26-j)*27))
 fk=50*Q(16**25,fac(25-j)*fac(26)*64**j)/(1-Q(16,(25-j)*27))
 assert fe<Q('2.1e-22') and fk<Q('1.1e-20')
# |Gs|<=4, |Gss|<=14, Z factor denominators F>=1, exp(-5)>1/150.
# 7/8 factors per product and uniform log thermal cap 29. Pad all raw
# value slots by 1e-16 * true Z and thermal by 1e-13 * true Z.
ep=150*Q(5**49,fac(49))/(1-Q(5,50))
ekp=150*49*Q(5**49,fac(49))/(1-Q(5,49))
assert ep<Q('1e-24') and ekp<Q('1e-22')
e0=Q('1e-16');e1=Q('1e-13')
def rr(t):return list(zip(*[iter(map(Q,t))]*2))
native_args=['3/5','4/5','0','0','5/13','0','12/13','0']
inputs=[native_args+n for n in (['1','0','0'],['-1','0','0'],['0','0','1'])]
if len(sys.argv)==12:
 coeff=list(map(Q,sys.argv[1:]));assert sum(v*v for v in coeff[:4])==sum(v*v for v in coeff[4:8])==sum(v*v for v in coeff[8:])==1
 assert all(abs(v.numerator)<2**63 and 0<v.denominator<2**63 for v in coeff)
 inputs=[list(map(str,coeff))]
 rows=[rr(subprocess.check_output([str(D/'solve'),f'native48_orbit_shell_sixth_4ax_input_{n}.txt',*inputs[0]],text=True).strip().split(','))for n in (145,151)]
else:
 assert len(sys.argv)==1
 rows=[rr(row)for row in csv.reader((D/'raw.csv').open())]
n=len(inputs);assert len(rows)==2*n
raw=[]
for l,r in zip(rows[:n],rows[n:]):
 box=[(max(a[0],b[0]),min(a[1],b[1]))for a,b in zip(l,r)]
 assert all(x<=y for x,y in box) and box[0][0]>0
 v=box[0][1]/(1-e0); raw.append([a(q,(-v*e,v*e))for q,e in zip(box,[e0,e1]*3)])
def log(j):
 z,k,s,ks,u,ku=j
 B,A,C,D,U,T=[d(v,z)for v in [k,s,u,ks,u,ku]]
 D=sub(D,m(A,B))
 return [B,A,D,sub(U,m(A,A)),sub(sub(T,m(B,U)),scalar(m(A,D),2))]
def fmt(row):return [str(v)for v in row]
R={}
if len(inputs)==3:
 for i,(x,y) in enumerate(zip(raw[0],raw[1])):
  y=scalar(y,-1 if i in (2,3)else 1)
  assert max(x[0],y[0])<=min(x[1],y[1])
 assert raw[2][2][0]<=0<=raw[2][2][1] and raw[0][2][1]<0
 gp=Path('ifnative-g7-sharp/receipt.json');G=json.loads(gp.read_text())
 assert tuple(map(Q,G['boundary'][str(list(X))]))==tuple(map(Q,native_args[:4]))
 Z,K,S,M=[tuple(map(Q,x))for x in G['true_Z_K_S_M']]
 assert S==M==(0,0)
 (z,k,s,ks,u,ku)=raw[0]
 joined=[m(Z,z),a(m(Z,k),m(K,z)),m(Z,s),a(m(Z,ks),m(K,s)),m(Z,u),a(m(Z,ku),m(K,u))]
 c1=m(K,s);c2=m(K,u);assert c1[1]<0 and c2[1]<0
 # k,s log derivative of G7 cancels at fixed shared frontier, but raw M,T strictly retain terms.
 R=dict(scaled_joint_raw=[fmt(x)for x in joined],shared_frontier=list(X),raw_KG7_times_S_U_approx=[list(map(float,c))for c in [c1,c2]],physical_joint_mixed_score_without_dependency_loss=fmt(log(raw[0])[-1]))
out=dict(scope='original fully integrated one core odd and its three actual even+five primitive neighbors; correct source mixture; G7 conditioned on remaining six frontier and c',boundary_roster=[X,C],integrated_odd=Y,actual_factors=sorted(L),examples=[dict(args=x,raw= list(map(fmt,j)),B_A_D_C_J_approx=[list(map(float,r))for r in log(j)])for x,j in zip(inputs,raw)],joint_with_G7=R,full_A34=False,sha={str(p.relative_to(Path.cwd())if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest()for p in [Path(__file__),native,D/'solve.cpp',D/'raw.csv',Path('ifnative-g7-sharp/receipt.json')]})
print(json.dumps(out,indent=2))
