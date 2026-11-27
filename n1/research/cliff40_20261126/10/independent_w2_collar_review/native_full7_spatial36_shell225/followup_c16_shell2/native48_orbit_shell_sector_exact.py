from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from contextlib import redirect_stdout
import io,json,runpy
with redirect_stdout(io.StringIO()):
 f=runpy.run_path('native48_orbit_shell_odd2_exact.py')
V=f["V"];pr=f['pr'];pl=f['pl'];mi=f['mi'];mu=f['mu'];dv=f['dv'];pad=f['pad'];mag=f['mag'];grow=f['grow']
j=25
for p in range(3):
 first=Q(2*j*factorial(j)*64**(j-p),factorial(j-p)*4**j*factorial(j)*factorial(j+1))
 assert first/(1-Q(16,(j+1-p)*(j+2)))<Q('1e-18')
j=49
assert Q(243*4*j**3*5**j,factorial(j))/(1-Q(5,j+1)*Q(j+1,j)**3)<Q('2e-14')
G=json.loads(Path('native48_orbit_shell_sector.json').read_text())
assert len(G['native_singletons'])==188 and min(len(x['field_ids']) for x in G['native_singletons'])>=3
r=tuple(map(Q,(1,8,36,8,72,356)));rp=tuple(x+Q('2e-14') for x in r)
def m(A,B):
 return tuple(sum(A[i]*B[n-i] for i in range(6) if 0<=n-i<6 and i//3+(n-i)//3<2 and i%3+(n-i)%3<3) for n in range(6))
def error(d):
 a=b=(1,0,0,0,0,0)
 for _ in range(d):a=m(a,r);b=m(b,rp)
 return tuple(y-x for x,y in zip(a,b))
def log1(x):
 assert 1<=x<=2
 t=(x-1)/(x+1);v=t;a=Q()
 for k in range(32):a+=2*v/(2*k+1);v*=t*t
 return (a,a+2*v/(1-t*t))
L2=log1(Q(2))
def ln(x):
 n=0
 while x<1:x*=2;n-=1
 while x>2:x/=2;n+=1
 return pl(mu((Q(n),)*2,L2),log1(x))
def logbox(x):return ln(x[0])[0],ln(x[1])[1]
def normalized(raw,d,mark_count):
 P=tuple(grow(tuple(x)) for x in raw);z=P[0];t=error(d)
 v=[dv(P[i],z) for i in (1,2,3)]
 ev=(t[3],2*t[2],2*t[5])
 k,b,c=[pad(a,e+t[0]*mag(a)) for a,e in zip(v,ev)]
 s,kss=(b,mi(c,mu(k,b))) if mark_count else ((Q(),)*2,(Q(),)*2)
 return dict(b=pad(z,t[0]/(1-t[0])*mag(z)),k=k,ss=s,mixed=kss)
def diff(U,T):return {k:mi(U[k],T[k]) for k in ('k','ss','mixed')}
def summary(X):return {k:pr(v) for k,v in X.items()}
def add(X,Y):return {k:pl(v,Y[k]) for k,v in X.items()}
L=logbox(dv(V[3]['base'],V[0]['base']))
pair=diff(V[3],V[0]);P=dict(pair)
z=(Q(0),)*2;G0=dict(k=z,ss=z,mixed=z)
R=[]
cum_m=20
for l in Path('native48_orbit_shell_sector_raw.jsonl').read_text().splitlines():
 q=json.loads(l,parse_float=Q);id=q['i'];record=G['native_singletons'][id];d=len(record['field_ids'])+1
 assert len(R)==id and record['actual_responding_mark_count']==q['mark_count']
 u=normalized(q['free'],d,q['mark_count']);v=normalized(q['fixed'],d,q['mark_count'])
 w=logbox(dv(u['b'],v['b']));L=pl(L,w)
 x=diff(u,v);G0=add(G0,x);P=add(P,x);cum_m+=q['mark_count']
 R.append(dict(site=record['site'],marks=q['mark_count'],release_local=summary(x),accumulated_mixed=pr(P['mixed']),partition_log_relative_accumulated=pr(L)))
assert len(R)==188 and cum_m==44 and all(not r['marks'] for r in R[7:])
B=json.load(open('native48_orbit_shell_conditional.json'),parse_float=Q)['physical_log_jets']
T=add(P,{k:tuple(v) for k,v in B.items()})
assert P['mixed'][0]*P['mixed'][1]>0
C0=(Q(1),)*2;half=(Q(1,2),)*2
six=(C0,z,mu(T['ss'],half),T['k'],z,mu(half,pl(T['mixed'],mu(T['ss'],T['k']))))
print(json.dumps(dict(actual_connected_two_odd_block_plus_disjoint_singletons=190,all_C1_haar=1504,
 all_literal_marks=79,active_marks=44,fixed_only_marks=35,actual_disjoint_fields=True,
 baseline_all_V_odd_fixed_conditional=True,connected_pair_release=summary(pair),
 exact_188_singleton_accumulation=summary(G0),combined_release=summary(P),
 partition_log_relative_to_all_odd_pinned=pr(L),partial_total_log=summary(T),partial_total_normalized_six=[pr(x) for x in six],
 each_block=R,not_full_T_B=True),indent=2))
