from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial,prod,isqrt
from functools import lru_cache
import csv,json
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
 u=[x*y for x in a for y in b];return min(u),max(u)
def div(a,b):
 assert b[0]>0
 return mul(a,(1/b[1],1/b[0]))
def scale(a,b):return mul(a,(b,b))
def pad(a,d):return a[0]-d,a[1]+d
def point(q,n=36):
 b=10**n
 return [str(Q(q[0]*b//1,b)),str(Q(-(-q[1]*b//1),b))]
def vals(a):
 q=[tuple(map(Q,a[:2])),tuple(map(Q,a[2:]))]
 return tuple(pad(s,Q('1e-20')*max(map(abs,s))) for s in q)
def over(a,b):return max(a[0],b[0])<=min(a[1],b[1])
def raw(n):
 a=list(csv.reader(open(f'if84-front{n}.csv')))
 assert len(a)==20 and a[0][0]=='B'
 r=list(map(Q,a[0][1:]))
 K={int(o[0]):vals(o[1:]) for o in a[1:12]}
 P={(int(o[0][1:]),int(o[1])):vals(o[2:]) for o in a[12:]}
 return r,K,P
H,N,P=raw(125);G,B,R=raw(131);assert len(N)==11 and len(P)==8
assert all(over(a,b) for t,v in [(N,B),(P,R)] for k in t for a,b in zip(t[k],v[k]))
assert all(Q('.96429')<q[0]<q[1]<Q('1.000001') and q[2]<Q('.01790') for q in (H,G))
v={};exec(Path('native48_orbit_shell_sixth_detached_data.py').read_text().split('n=int(sys.argv')[0],v)
W=(v['X']|v['Q']|{v['bridge'],(4,7,6,2),(3,8,5,1),(3,8,7,1)})-set(map(tuple,v['D']['boundary']))
assert len(W)==83
q=(1,6,5,3);x=(1,7,4,3);y=(3,7,4,5);z=(1,7,6,3);C1=v['C1'];co=v['co'];mm=v['mm'];fin=v['fin'];nb=v['neighbors']
rem=sorted(v['remaining']-W);assert q in rem and len(rem)==7
contacts={str(p):sorted(v['go'][p]&W) for p in rem}
assert all(len(r)>=2 for r in contacts.values())
assert v['go'][q]&W=={x,z} and v['go'][v['bridge']]&(W-{v['bridge']})=={x,y}
dual={}
for c in sorted(fin[q]):
 a=set(nb(c))&(W|{q});h,e,f=mm([co(c,w) for w in set(nb(c))-a])
 assert e==f==0 and all(co(c,w)==(1,0) for w in a)
 dual[c]=(sorted(a),h)
assert sorted(h for a,h in dual.values())==[6,6,7,7,7,7]
assert mm([co(q,p) for p in set(nb(q))-C1.keys()])==[2,0,0]
assert not (fin[q] & ({tuple(u) for u in v['RE']['physical_new_C1']}|fin[v['bridge']]))
path=[y,(3,8,5,5),(3,8,6,5),(3,7,6,5),(2,7,6,4),z]
assert [v['E'][tuple(sorted((a,b)))] for a,b in zip(path,path[1:])]==[6,8,8,6,6]
# Native Taylor remainder calipers (all four phase-zero F7 plus the two bonds).
s=Path('native48_orbit_shell_sixth_halves.py').read_text();exec(s[s.index('def bb('):s.index('def angular(')])
for n in (125,131):
 old=Path(f'native48_orbit_shell_sixth_hinge_input_{n}.txt').read_text().splitlines()
 new=Path(f'if84-front-{n}.txt').read_text().splitlines()
 assert old[:-1]==new[:-1] and new[-1]=='2 4 7 1 7 1 7 1 7 1'
assert Q(9*2**49,factorial(49))/(1-Q(2,50))<Q('1e-32')
for j in (0,1):
 p=25
 assert Q(2*p*64**(p-j),factorial(p-j)*4**p*factorial(p+1))/(1-Q(16,(p+1-j)*(p+2)))<Q('1e-18')
assert Q(2*23)*bb(11)**2*1000<Q('1e-35')
def full(s):
 a=b=(Q(0),Q(0))
 for l,(v,w) in N.items():
  sgn=(2*l+1)*s**l
  a=add(a,scale(v,sgn));b=add(b,scale(w,sgn))
 return pad(a,N[0][0][1]*Q('1e-14')),pad(b,N[0][0][1]*Q('1e-11'))
plus,kp=full(1);minus,km=full(-1)
w=div(sub(plus,minus),add(plus,minus))
assert Q('.000931')<w[0]<w[1]<Q('.000933')
kw=scale(sub(div(kp,plus),div(km,minus)),2)
assert kw[0]>0
O={int(t[0]):vals(t[1:]) for t in list(csv.reader(open('native48_orbit_shell_sixth_hinge_raw_125.csv')))[1:]}
def expand(D,j,k=None):
 s=D[0 if k is None else (k,0)][0][1]
 a,b=D[j if k is None else (k,j)]
 return pad(a,s*Q('1e-14')),pad(b,s*Q('1e-11'))
def rr(l,D,k=None):
 a,b=expand(D,l,k);c,d=expand(D,0,k)
 return div(a,c),sub(div(b,a),div(d,c))
loops={}
for l in (1,2,3):
 amp=(Q(2*l+1),)*2;score=(Q(0),)*2
 for D,k in [(O,None),(N,None),(P,6),(P,6),(P,6),(P,8),(P,8)]:
  a,b=rr(l,D,k)
  assert a[0]>0
  amp=mul(amp,a);score=add(score,b)
 assert amp[0]>0
 loops[str(l)]=dict(relative_value=point(amp,54),relative_k_change=point(mul(amp,score),54))
assert Q(loops['3']['relative_value'][0])>0
assert 110*5000*w[0]>9
# For the exact scalar detached normalized channels, D_l/D_0<=1 by positive marginal.
tail=4*11*bb(5)**4
assert tail<Q('3e-31')
J=dict(scope='native candidate actual 84 graph and local transfer, no 84 mixed sign or integrated result',candidate=q,current=83,remaining_c1_contacts=contacts,actual_degree_replacing_next_unary=48,direct_h=2,literal_two_bonds=[p for p,(a,h) in dual.items() if h==6],literal_private_four=[p for p,(a,h) in dual.items() if h==7],separable_lower_w=point(w,20),local_k_cross_odds_derivative=point(kw,20),fixed_radial_cylinder_winding_l123_vs_monopole=loops,native_detached_path=path,base_equal_mode_tail_L4_over_monopole=point((Q(0),tail),38),overlap_count=38,source_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in ['if83-joined.json','if84-front125.csv','if84-front131.csv','native48_orbit_shell_sixth_interface84_front.cpp','native48_orbit_shell_sixth_hinge_raw_125.csv']})
Path('if84-front-exact.json').write_text(json.dumps(J,indent=2)+'\n')
print('min rank one',list(map(float,w)),'dlogcross',list(map(float,kw)),'winding:',{k:[float(Q(s)) for s in r['relative_value']] for k,r in loops.items()},'base tail',float(tail))
