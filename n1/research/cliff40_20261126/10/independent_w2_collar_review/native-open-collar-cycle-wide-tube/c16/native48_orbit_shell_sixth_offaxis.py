from pathlib import Path
from fractions import Fraction as Q
from math import factorial,prod,isqrt
from functools import lru_cache
from hashlib import sha256
import csv,json,sys
# Source-bound geometry and exact positive harmonic transfer.
from functools import lru_cache
exec(Path('native48_orbit_shell_sixth_sweep.py').read_text().split('base_components=')[0])
source=Path('native48_orbit_shell_sixth_halves.py').read_text()
exec(source[source.index('def bb('):source.index('def angular(')])
orig=Path('native48_orbit_shell_sixth_81_exact.json');O=json.loads(orig.read_text())
S0=Path('native48_orbit_shell_sixth_4ax_geom_125.json');r= json.loads(S0.read_text())
assert O['all81_independently_contracted'] and r['outer_arm_lengths']==[4,14,14]
P=Path('native48_orbit_shell_sixth_loop_geom_125.json');G=json.loads(P.read_text())
active={tuple(x) for x in G['true_C1']}
nodes={tuple(a) for a,b,y,h in G['reexpanded_edges']}|{tuple(b) for a,b,y,h in G['reexpanded_edges']}
pin=(0,11,4,4)
W=set(map(tuple,json.loads(Path('native48_orbit_shell_sixth_halves.json').read_text())['half_cut'][1]['right']))
assert pin in W-nodes and len(fin[pin]&active)==1 and not src[pin]
assert all(o['phase']==0 for y in fin[pin] for o in C1[y]['odd'])
leg=tuple(O['actual_axial_legs'][0])
assert len([e for e in G['reexpanded_edges'] if list(leg) in e[:2]])==1
ang0=next(e for e in G['reexpanded_edges'] if list(leg) in e[:2]);assert ang0[-1]==6
assert all(o['phase']==0 for o in C1[tuple(ang0[2])]['odd'])
assert tuple(G['reintroduced'][0]) not in neighbors(pin)
Ephys=8*len(active)+sum(len(set(neighbors(v))-C1.keys()) for v in nodes if v not in {tuple(x) for x in G['boundary']+G['reintroduced']})+121
assert Ephys<2500
# Check actual local score budgets against branch source/field reassignment.
R=iter(Path('native48_orbit_shell_sixth_4ax_input_125.txt').read_text().splitlines())
nr,nn,nc=map(int,next(R).split())
for _ in range(nr):next(R)
ns=[];loc={}
for j in range(nn):
 par,le,h,new=map(int,next(R).split());ns.append((par,le,h))
 if le<0:
  terms=list(map(int,next(R).split()));loc[j]=terms
arm_fields=[]
for l in (1,2,3):
 j=next(i for i,x in enumerate(ns) if x[1]==l);score=length=0
 while ns[j][0]>=0:
  if j in loc:
   h,d,e,n,*U=loc[j];assert d==e==0 and len(U)==4*n and all(U[4*i+1]==U[4*i+2]==0 for i in range(n))
   score+=2*abs(h)+8*n
  j=ns[j][0];length+=1
 assert length=={1:4,2:14,3:14}[l] and score<512
 arm_fields.append(score)

def up100(x):
 a=10**30;return Q(-(-x*a//1),a)
def clean(length,chord):
 # Ratio exact branch l to scalar: a_l^length with refined actual h6 bound a_l.
 # Differences of Legendre P_l finite chord use min(2,D_l*delta).  For l>=2 the
 # successive product incl denominator, k multipliers, factor2 if chord bound
 # saturates and Legendre prefactors is <=1/2; retain explicit l=1 and tail at l=2.
 def modes(l):
  note=up100(bb(l)*improve(l))
  lip=Q(2) if chord is None else min(Q(2),Q(l*(l+1),2)*chord)
  amp=Q(2)*(2*l+1)*note**length*lip # final exact value >= half its monopole
  kd=Q(512)+length*(16+2*l) # upper bound on actual k dual at local/on-link factors
  return amp,amp*kd
 a,b=modes(1);c,d=modes(2)
 return up100(a+2*c),up100(b+2*d)
def comb(A,B):
 # Relative controlled raw kernel product and its k derivative; local score caps <=2500.
 a,ak=A;b,bk=B;E=Q(2500)
 e0=(1+a)*(1+b)-1
 e1=ak*(1+b)+bk*(1+a)+E*(a+b)
 return up100(e0),up100(e1)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mul(a,b):
 k=[x*y for x in a for y in b];return min(k),max(k)
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def pad(a,e):return a[0]-e,a[1]+e
def out(a,n=12):
 b=10**n;return [float(Q(a[0]*b//1,b)),float(Q(-(-a[1]*b//1),b))]
def jet(Z):
 z,x,y,k,p,t=Z
 S,Y,K,P,T=[div(q,z) for q in (x,y,k,p,t)]
 KS=sub(P,mul(K,S))
 kss=sub(sub(T,mul(K,Y)),mul((Q(2),)*2,mul(S,KS)))
 return S,KS,kss
def bounds(d0,d1):
 E=Q(2500);M=Q(7);S=M*M+M
 return d0,M*d0,S*d0,E*d0+d1,(E*M+M)*d0+M*d1,(E*S+2*M*M+M)*d0+S*d1
A=clean(14,None)
OL=comb(A,A)
short=Q(sys.argv[1]) if len(sys.argv)>1 else Q(1,200)
assert 0<=short<=2
BS=clean(4,short)
all_three=comb(OL,BS)
rad=Q(1,500000) # each small quaternion/axis chord <=2e-6
# B0 clean boundary bond and one fixed original odd entering exactly one active C1.
# Use direct signed primitive exponent before even integration, same integrated law.
rho=2*rad;dr=rho/(1-rho)
# Sequence step two on the already-tilted original expanded law; this still
# works when the moved pinned odd lies inside previously collapsed outer B2.
Eout=bounds(*OL); E3=bounds(*all_three); E2=bounds(dr,dr)
Efull=tuple(up100(a+(1+all_three[0])*b) for a,b in zip(E3,E2))
rows={}
errs=[up100(Q(str(x))*(1+Q('1e-14'))+Q('1e-25')) for x in O['relative_model_error_pads']]
assert len(errs)==6
for row in csv.reader(Path('native48_orbit_shell_sixth_81_raw_125.csv').read_text().splitlines()):
 a=tuple(map(int,row[:4]));q=list(map(Q,row[4:]))
 v=[pad(tuple(q[i:i+2]),Q('1e-19')*max(map(abs,q[i:i+2]))) for i in (0,4,8,2,6,10)]
 Zup=v[0][1]/(1-errs[0]);Z=[pad(t,e*Zup) for t,e in zip(v,errs)]
 # Relative perturbation anchored to exact physical Z; raw y score is same centered +121.
 f=jet([pad(t,e*Zup) for t,e in zip(Z,Efull)])
 o=jet([pad(t,e*Zup) for t,e in zip(Z,Eout)])
 assert o[2][1]<0 and f[2][1]<0
 rows[a]=(o,f)
assert len(rows)==81
def envelope(i,c):return out((min(v[i][c][0] for v in rows.values()),max(v[i][c][1] for v in rows.values())))
print(json.dumps(dict(original81_receipt=sha256(orig.read_bytes()).hexdigest(),same_81_anchor_cells_not_new_independent_count=True,
 arbitrary_simultaneous_outer_B2_B3_S2=True,original_centered_primitive_score_cap_actual=Ephys,local_clean_arm_score_caps=arm_fields,outer_only_raw_relative_errors=list(map(float,Eout)),outer_only_all81_log_kss_envelope=envelope(0,2),
 full_B0_axis_chord=float(rad),full_B1_axis_chord=float(short),full_pinned_odd_chord=float(rad),source_neutral_fixed_odd=pin,
 source_neutral_active_C1=sorted(fin[pin]&active),omitted_source_free_fixed_factors=sorted(fin[pin]-active),
 full_chord_and_outer_raw_errors=list(map(float,Efull)),full_chord_and_outer_all81_log_kss_envelope=envelope(1,2),
 outer_only_representative_1111=[out(v) for v in rows[1,1,1,1][0]],full_representative_1111=[out(v) for v in rows[1,1,1,1][1]],
 base_law_centered_k_offset_121=True,no_integration_over_other_pinned_odds=True),indent=2))
