from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
P=Path('fifth-dominant-spatial8.py')
assert sha256(P.read_bytes()).hexdigest()=='cd11cff35fed0fa8cfa9d888559f65125a527bca0afb7f7d7a9ca0429ffe7cfe'
t=P.read_text()
txt=t[:t.index('seed=rank_seed()')]
a=txt.index(' tag,ind,par,v=row;positive_qs(ind)')
b=txt.index(' qdelta,sdelta,wdelta=',a)
txt=txt[:a]+''' tag,xyz=row
 for rt in xyz:assert sum(u*u for u in rt)==1
 q,s,w=[list(map(ivf,rt)) for rt in xyz]
'''+txt[b:]
txt=txt.replace('tag=tag, q_s_numerators_den16=ind,c_branch=par,w_exact=list(map(str,wf)),','tag=tag, xyz_exact=[[str(x) for x in u] for u in xyz],')
exec(compile(txt,str(P),'exec'),globals())
D=Path('fifth-positive-spatial12.json')
assert sha256(D.read_bytes()).hexdigest()=='27f52f7885258fb56c04627cfbac0886fea83aa6802758d05d370a1a226c47c8'
D=json.loads(D.read_text())
assert F(D['h0_exact'])==xx
loc=[[[F(v) for v in row] for row in a] for a in D['spatial_node_quaternions_exact']]
assert len(loc)==12 and len({tuple(tuple(t) for t in p) for p in loc})==12
def box(p):return DI(F(p[0]),F(p[1]))
wt=list(map(box,D['positive_raw_weights_exact']))
assert min(a.l for a in wt)>0
M9=d((0,0));P9=d((0,0))
for i,row in enumerate(loc):
 z=run((D['indices'][i],row))
 print(json.dumps(z),flush=True)
 M9=M9+wt[i]*box(z['mark_reduced_exact']);P9=P9+wt[i]*box(z['pf_reduced_exact'])
assert P9.l>0
print(json.dumps(dict(status='TWELVE_ACTUAL_POSITIVE_RULE_SIGNED_VALUES_ONLY_NOT_FULL_G',
 exact_basis_weights_applied_to_actual_mark=True, native_direct60_verified=12*36,
 finite_rule_raw_mark_display=fl(M9),finite_rule_raw_mark_exact=intv(M9),
 finite_rule_unmarked_pf_display=fl(P9),finite_rule_unmarked_pf_exact=intv(P9),
 finite_rule_input_width_display=float(M9.h-M9.l),
 missing_full_basis_calibration=True)),flush=True)
