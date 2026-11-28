from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial
import csv,json
def exec_file(a,stop):
 n={};exec(Path(a).read_text().split(stop)[0],n);return n
v=exec_file('native48_orbit_shell_sixth_detached_data.py','n=int(sys.argv')
q1=(4,7,6,2);q2=(3,8,5,1);q3=(3,8,7,1)
A2=(3,7,4,1);A3=(3,7,8,1)
W=(v['X']|v['Q']|{v['bridge'],q1,q2,q3})-set(map(tuple,v['D']['boundary']))
assert len(W)==83
fin=v['fin'];nb=v['neighbors'];co=v['co'];mm=v['mm']
pair=[(A3,q3,(3,8,8,1)),(q3,q2,(3,8,6,1)),(q2,A2,(3,8,4,1))]
AUX=set(map(tuple,v['D']['reintroduced']))|v['AUX']
assert not (fin[q1]&(fin[q2]|fin[q3])) and all(not (AUX&set(nb(q))) for q in (q2,q3))
assert fin[q2]&fin[q3]=={(3,8,6,1)} and all(not v['src'][q] for q in (q2,q3))
assert not ({tuple(c) for c in v['RE']['physical_new_C1']} & (fin[q2]|fin[q3]))
assert not (fin[v['bridge']] & (fin[q2]|fin[q3]))
for a,b,c in pair:
 assert set(nb(c))&W=={a,b} and co(c,a)==co(c,b)==(1,0)
 assert mm([co(c,q) for q in set(nb(c))-{a,b}])==[6,0,0]
for q in (q2,q3):
 js=[]
 for c in fin[q]-{c for _,_,c in pair}:
  assert set(nb(c))&W=={q}
  b,k=co(c,q);vec=mm([co(c,a) for a in set(nb(c))-{q}]);assert k==0 and vec[1:]==[0,0]
  js.append((vec[0],b))
 assert sorted(js)==[(3,1),(7,1),(7,1)]
 assert mm([co(q,a) for a in set(nb(q))-v['C1'].keys()])==[3,0,0]
w=exec_file('native48_orbit_shell_sixth_4ax_data.py','n=int(sys.argv')
C=w['C'];i=C.index(w['markRoot']);C=C[i+1:]+C[:i+1]
assert C[5]==A3 and C[8]==A2
assert [w['E'][tuple(sorted((a,b)))][1] for a,b in zip(C[5:8],C[6:9])]==[6,6,6]
assert w['U'][A2].count((7,0,0,1))==w['U'][A3].count((7,0,0,1))==3
assert w['post'][46]==A3 and w['post'][15]==A2
# New pipe integrates 48 direct degree+3*24 unary+2*24 bonds per new local radial variable.
assert 48+3*24+2*24<=249
# Two physical parallel arcs length three each. Exact high modes relative to both monopoles,
# discarded because p>L, q>L or l>L, require p>=6 or q>=6 (triangle).
def bb(l):return Q(2,2**l*factorial(l+1)*prododd(l))
def prododd(l):
 p=1
 for m in range(1,2*l+2,2):p*=m
 return p
assert 64*8*13*bb(6)**3<Q('1e-26')
assert 64*8*13*bb(6)**3*5000<Q('1e-22')
# Independent exact polynomial control of every Gaunt formula entry.
pp=[[Q(1)],[Q(0),Q(1)]]
for n in range(1,11):
 a=[Q(0)]*(n+2)
 for k,z in enumerate(pp[n]):a[k+1]+=z*Q(2*n+1,n+1)
 for k,z in enumerate(pp[n-1]):a[k]-=z*Q(n,n+1)
 pp.append(a)
def con(a,b):
 x=[Q(0)]*(len(a)+len(b)-1)
 for i,z in enumerate(a):
  if z:
   for j,w in enumerate(b):
    if w:x[i+j]+=z*w
 return x
for p in range(12):
 for q in range(p+1):
  f=con(pp[p],pp[q])
  for l in range(12):
   g=(p+q+l)//2
   t=Q(0) if (p+q+l)%2 or min(g-l,g-p,g-q)<0 else Q(factorial(g)**2*factorial(2*g-2*l)*factorial(2*g-2*p)*factorial(2*g-2*q),factorial(g-l)**2*factorial(g-p)**2*factorial(g-q)**2*factorial(2*g+1))
   assert sum(z/Q(i+1) for i,z in enumerate(con(f,pp[l])) if i%2==0)==t
# Extend prior cap by positive raw Taylor remainder envelopes for the two new local fields
# and original nonseparable parallel arc; no prior 81/82 run is repeated.
here=Path('native48_orbit_shell_sixth_near_exact.py').read_text()
here=here.replace('native48_orbit_shell_sixth_near.cpp','native48_orbit_shell_sixth_near_interface83.cpp').replace('near125.csv','if83-125.csv').replace('near131.csv','if83-131.csv')
a=here.index('for N,W in [(125,P),(131,R)]:');b=here.index('# Additional bounded',a)
here=here[:a]+here[b:]
here=here.replace('q,ee in zip(P[v],Err)','q,ee in zip(P[v], [v+Q(t) for v,t in zip(Err,(\'1e-12\',\'1e-9\',\'1e-9\',\'1e-8\',\'1e-6\',\'1e-6\'))])')
here=here.replace('256^226','256^48').replace('restored_old_intervals_overlaps\':12','restored_old_intervals_overlaps\':0').replace("'active_actual':43","'active_actual':46").replace('native48_orbit_shell_sixth_near_exact.json','if83-near.json')
exec(here,{})
s=Path('native48_orbit_shell_sixth_hinge_close.py').read_text().replace('native48_orbit_shell_sixth_near_exact.json','if83-near.json').replace('native48_orbit_shell_sixth_hinge_close_exact.json','if83-joined.json')
s=s.replace('80 actual all-e0','83 actual all-e0').replace('fixed remaining 10 right odds','fixed remaining 7 right odds')
exec(s,{})
j=Path('if83-joined.json');d=json.loads(j.read_text());d.update(actual_interface_new=q3,actual_interface_held_from_82=[q1,q2],full_native_83_profiles=83,cap_actual=57,both_physical_5_to_8_ring_arcs='three true h6 bonds',pair_fields=pair,proof_gaunt_witness_exact_polynomial_count=936,interface_bank_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in ['if83-125.csv','if83-131.csv','native48_orbit_shell_sixth_near_interface83.cpp','make_interface83.py']})
j.write_text(json.dumps(d,indent=2)+'\n')
