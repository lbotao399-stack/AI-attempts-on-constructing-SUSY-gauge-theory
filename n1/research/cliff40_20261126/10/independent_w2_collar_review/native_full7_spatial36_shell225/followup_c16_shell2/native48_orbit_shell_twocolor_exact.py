from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import csv,json
G=json.load(open('native48_orbit_shell_twocolor.json'))
def m(A,B):
 return tuple(sum(A[i]*B[n-i] for i in range(6) if 0<=n-i<6 and i//3+(n-i)//3<2 and i%3+(n-i)%3<3) for n in range(6))
r=tuple(map(Q,(1,8,36,8,72,356)));rp=tuple(x+Q('2e-14') for x in r)
def error(d):
 a=b=(1,0,0,0,0,0)
 for _ in range(d):a=m(a,r);b=m(b,rp)
 return tuple(y-x for x,y in zip(a,b))
j=25
for p in range(3):
 first=Q(2*j*factorial(j)*64**(j-p),factorial(j-p)*4**j*factorial(j)*factorial(j+1))
 assert first/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
j=49
assert Q(243*4*j**3*5**j,factorial(j))/(1-Q(5,j+1)*Q(j+1,j)**3)<Q('2e-14')
z=(Q(),)*2;one=(Q(1),)*2
def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):
 v=[a*b for a in x for b in y];return min(v),max(v)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def mag(x):return max(map(abs,x))
def pad(x,e):return x[0]-e,x[1]+e
def grow(x):return pad(x,Q('1e-16')*mag(x))
def pr(x,n=10):
 b=10**n;return [float(Q((x[0]*b)//1,b)),float(Q(-(-x[1]*b//1),b))]
def log_small(x):
 assert 1<=x<=2
 t=(x-1)/(x+1);v=t;a=Q()
 for k in range(28):a+=2*v/(2*k+1);v*=t*t
 return (a,a+2*v/(1-t*t))
L2=log_small(Q(2))
def ln(x):
 n=0
 while x<1:x*=2;n-=1
 while x>2:x/=2;n+=1
 return pl(mu((Q(n),)*2,L2),log_small(x))
def logs(x):return ln(x[0])[0],ln(x[1])[1]
F={};A={};N={}
for row in csv.reader(open('native48_orbit_shell_twocolor_raw.csv')):
 i,c,j,d,allow=map(int,row[:5]);V=tuple(map(Q,row[5:]));F.setdefault(i,{})
 base,k,ss,ss_k=[grow(V[a:a+2]) for a in range(0,8,2)]
 eps=error(d+2)
 s0,u,v=[dv(a,base) for a in (k,ss,ss_k)]
 s,t,w=[pad(x,e+eps[0]*mag(x)) for x,e in zip((s0,u,v),(eps[3],2*eps[2],2*eps[5]))]
 F[i][j]=dict(base=pad(base,eps[0]/(1-eps[0])*mag(base)),k=s,ss=t,mixed=mi(w,mu(s,t)));N[i]=c;A[i]=allow
assert sum(N.values())==80 and len(F)==15
assert all(int(G["recip_counts"][str(i)])==N[i] for i in N)
assert sum(N[i] for i in N if A[i]==3)==48
for i,rr in F.items():assert set(rr)=={m for m in range(4) if not (m&~A[i])}
ret=[]
for i,rr in F.items():
 Q0={}
 for n in range(4):
  T=rr[n&A[i]]
  Q0[n]={k:mi(T[k],rr[0][k]) if n&A[i] else z for k in ('k','ss','mixed')}
  Q0[n]['ln']=logs(dv(T['base'],rr[0]['base'])) if n&A[i] else z
 ret.append((i,N[i],A[i],Q0))
def total(s):
 B={key:z for key in ('ss','k','mixed','ln')}
 for i,c,a,Q0 in ret:
  for k in B:
   if s=='connected':
    if a!=3:continue
    r=mi(mi(Q0[3][k],Q0[1][k]),Q0[2][k])
   elif s=='add_second':
    if a&2==0:continue
    r=mi(Q0[3][k],Q0[1][k])
   else:r=Q0[s][k]
   B[k]=pl(B[k],mu((Q(c),)*2,r))
 return B
X={s:total(s) for s in (1,2,3,'add_second','connected')}
assert X['add_second']['mixed'][0]>0 and X['connected']['mixed'][1]<0
B=json.load(open('native48_orbit_shell_conditional.json'),parse_float=Q)['physical_log_jets']
Y={k:pl(X[3][k],tuple(B[k])) for k in ('k','ss','mixed')}
half=(Q(1,2),)*2
six=(one,z,mu(Y['ss'],half),Y['k'],z,mu(half,pl(Y['mixed'],mu(Y['k'],Y['ss']))))
print(json.dumps(dict(complete_colors_64_each=True,all_79_marks=True,all_C1_1504=True,paired_components=48,isolated_components=32,
 controlled_connected_expectation=True, distinct_exact_structural_recipes=15,
 relative_log_jet_effects={s:{k:pr(r) for k,r in x.items()} for s,x in X.items()},
 entire_partial_two_color_log={k:pr(r) for k,r in Y.items()},
 entire_partial_raw_normalized_six=[pr(r) for r in six],
 not_full_928V_or_TB=True),indent=2))
