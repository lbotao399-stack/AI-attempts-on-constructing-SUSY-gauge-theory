from pathlib import Path
import sys,json
sys.path.insert(0,str(Path.cwd()))
s=Path('ifleft74/patch_geometry.py').read_text()
exec(s[:s.index('Z=cut_schedule')])
z=(5,2,5,3);w=(5,2,7,3);p2=(5,3,8,3);mid=(5,2,6,3)
T2=T|{z,w}; assert {z,w}<=L-S and len(L-(S|{z,w}))==69
survive={}
profiles2={}
for f in sorted(Y):
 a=set(nb(f))&T2
 if len(a)>1:
  assert all(co(f,u)==(1,0) for u in a)
  survive[f]=(sorted(a),mm([co(f,u) for u in set(nb(f))-a]))
assert survive=={
 (5,2,4,3):(sorted([z,p1]),[6,0,0]),
 mid:(sorted([z,w,x2]),[5,0,0]),
 (5,2,8,3):(sorted([w,p2]),[6,0,0]),
 (5,3,4,4):(sorted([p1,y1]),[6,-1,1]),
 (5,3,6,4):(sorted([x2,y2]),[6,-1,1])}
assert not any(set(e)<=T2 for e in pure)
for a in sorted(T2):
 u=sorted(mm([co(f,t) for t in set(nb(f))-{a}])[0] for f in Y if set(nb(f))&T2=={a} and f!=(4,3,4,3))
 d=mm([co(a,q) for q in nb(a) if tuple(sorted((a,q))) in pure]);assert d[1:]==[0,0]
 profiles2[a]=(d[0],u)
assert profiles2[z]==profiles2[w]==(2,[3,7,7,7])
assert profiles2[p1]==(3,[7]) and profiles2[p2]==(3,[3,7,7])
assert profiles2[x2]==(4,[3,7]) and all(profiles2[k]==profiles[k] for k in T-{p1,p2,x2})
J=dict(full_right_bridge_not_used=True,actual_left_integrated_odds=sorted(S|{z,w}),left_frozen=69,external_pins=sorted(P),true_even_midpoint=mid,nonunary_factors={str(k):v for k,v in survive.items()},unaries={str(k):v for k,v in profiles2.items()},no_hidden_extra_primitives=True)
Path('ifleft74-bridge/geometry.json').write_text(json.dumps(J,indent=2)+'\n')
print('literal left five-odd topology passes')
