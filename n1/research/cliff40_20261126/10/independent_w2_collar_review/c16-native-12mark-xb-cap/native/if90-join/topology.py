from pathlib import Path
import sys; sys.path.insert(0,str(Path.cwd()))

from fractions import Fraction as Q
import json
from itertools import combinations
s=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(s[s.index('v={};'):s.index('ng={};')])
q=(3,7,6,1)
t1,t2=(3,6,6,1),(3,8,6,1)
t3,t4,t5=(4,7,6,1),(2,7,6,1),(3,7,6,0)
a,b=(4,7,6,2),(2,7,6,2)
assert q not in full and q in v['remaining'] and not v['src'][q]
assert len(full|{q})==90 and full|{q}==v["W"] and q not in X
prev=capW
capW=prev|{q}
Y=set().union(*(v['fin'][j] for j in capW))
assert len(Y)==244 and sum(len(set(nb(j))-v['C1'].keys()) for j in capW)==192
assert v['fin'][q]=={t1,t2,t3,t4,t5}
assert v['go'][q]&full=={a,b,(3,6,5,1),(3,6,7,1),(3,8,5,1),(3,8,7,1)}
assert mm(co(q,w) for w in set(nb(q))-v['C1'].keys())==[3,0,0]
for u,C1_old,h in [(t1,{(3,6,5,1),(3,6,7,1)},5),(t2,{(3,8,5,1),(3,8,7,1)},5),(t3,{a},2),(t4,{b},6),(t5,set(),7)]:
 assert set(nb(u))&full==C1_old and q in set(nb(u))
 assert all(co(u,t)==(1,0) for t in C1_old|{q})
 assert mm([co(u,t) for t in set(nb(u))-C1_old-{q}])==[h,0,0]
assert not (v['fin'][q]&{tuple(t) for t in v['RE']['physical_new_C1']})
print('native q90 exact graph: 90=64+26, 244 C1, 192 ordinary links, 2 shared h5 mids, 2 distinct h2/h6 terminals, private h7; no source or shell change')
