from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json,sys
mask=int(sys.argv[1])
assert mask in (1,3)
here=Path('native48_orbit_shell_sixth_near_exact.py').read_text()
# Verify source before running numerical pipeline, in a separate namespace.
v={};exec(Path('native48_orbit_shell_sixth_detached_data.py').read_text().split('n=int(sys.argv')[0],v)
W0=(v['X']|v['Q']|{v['bridge']})-set(map(tuple,v['D']['boundary']))
H=v['fin'];nb=v['neighbors'];co=v['co'];mm=v['mm']
p=(4,7,6,2);q=(3,8,5,1)
x=(5,7,6,3);y=(3,7,4,1)
t=(5,7,6,2);u=(3,8,4,1)
assert {p,q}<=v['remaining'] and p!=v['bridge']!=q
assert not(H[p]&H[q])
assert all(not v['src'][o] for o in (p,q))
assert not ({tuple(c) for c in v['RE']['physical_new_C1']} & (H[p]|H[q]))
for o,leaf,c,expected in [
 (p,x,t,[(3,1),(5,-1)]),
 (q,y,u,[(3,1),(7,1),(7,1),(7,1)])]:
 assert v['go'][o]&W0=={leaf} and (set(nb(c))&W0)=={leaf}
 assert set(nb(o)).isdisjoint(map(tuple,v['D']['reintroduced']))
 assert mm([co(o,w) for w in set(nb(o))-v['C1'].keys()])==[3,0,0]
 assert co(c,o)==co(c,leaf)==(1,0) and mm([co(c,w) for w in set(nb(c))-{o,leaf}])==[6,0,0]
 specs=[]
 for d in H[o]-{c}:
  assert set(nb(d))&W0==set()
  b,phase=co(d,o);rest=mm([co(d,w) for w in set(nb(d))-{o}])
  assert phase==0 and rest[1:]==[0,0]
  specs.append((rest[0],b))
 assert sorted(specs)==expected
w={};exec(Path('native48_orbit_shell_sixth_4ax_data.py').read_text().split('n=int(sys.argv')[0],w)
assert w['post'][23]==x and w['post'][15]==y
assert all(w['U'][z].count((7,0,0,1))==3 for z in (x,y))
assert Path('if82-0-125.csv').read_bytes()==Path('near125.csv').read_bytes()
# Finite replacement adds no old-ball angular degree (new spectators integrate only l=0).
assert 48+24*4+24<=249
assert 8*(262+36+4+69+10+1+5+3+2)+168<5000
# Reuse native cap interval machinery but add conservative pointwise K/F Taylor slack
# in ratio-to-projected live base. Never compare the changed branch against old k jet.
here=here.replace('native48_orbit_shell_sixth_near.cpp','native48_orbit_shell_sixth_near_interface82.cpp').replace('near125.csv',f'if82-{mask}-125.csv').replace('near131.csv',f'if82-{mask}-131.csv')
a=here.index('for N,W in [(125,P),(131,R)]:');b=here.index('# Additional bounded',a)
here=here[:a]+here[b:]
here=here.replace('q,ee in zip(P[v],Err)','q,ee in zip(P[v], [v+Q(t) for v,t in zip(Err,(\'1e-12\',\'1e-9\',\'1e-9\',\'1e-8\',\'1e-6\',\'1e-6\'))])')
here=here.replace('256^226','256^48').replace('restored_old_intervals_overlaps\':12','restored_old_intervals_overlaps\':0').replace("'active_actual':43",f"'active_actual':{44 if mask==1 else 45}").replace('native48_orbit_shell_sixth_near_exact.json',f'if82-near-{mask}.json')
exec(here,{})
# Contract new near with same actual old-q hinge/detached and reuse directed 26-shell
# score transfer (which was already valid for E=5000). Local output per mask only.
s=Path('native48_orbit_shell_sixth_hinge_close.py').read_text().replace('native48_orbit_shell_sixth_near_exact.json',f'if82-near-{mask}.json').replace('native48_orbit_shell_sixth_hinge_close_exact.json',f'if82-joined-{mask}.json')
s=s.replace('80 actual all-e0',f'{81 if mask==1 else 82} actual all-e0').replace('fixed remaining 10 right odds',f'fixed remaining {9 if mask==1 else 8} right odds')
exec(s,{})
from hashlib import sha256
j=Path(f'if82-joined-{mask}.json');d=json.loads(j.read_text());d.update(actual_interface_added=[p] if mask==1 else [p,q],active_actual=81 if mask==1 else 82,original_80_identical_zero_control=True,new_actual_reconstructed_cap_counts=55 if mask==1 else 56,strict_fractional_scale=d['correct_raw_scale'],interface_bank_hashes={p:sha256(Path(p).read_bytes()).hexdigest() for p in [f'if82-{mask}-125.csv',f'if82-{mask}-131.csv','if82-0-125.csv','native48_orbit_shell_sixth_near_interface82.cpp','make_interface82.py']})
j.write_text(json.dumps(d,indent=2)+'\n')
