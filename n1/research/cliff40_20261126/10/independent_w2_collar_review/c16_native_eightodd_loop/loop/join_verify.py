from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import csv,json
D=Path('ifleft74-loop')
text=Path('ifleft74/verify.py').read_text()
T=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(T[T.index('def add'):T.index('def raw')])
exec(text[text.index('def pr('):text.index('A,B=rd')])
def pick(fn,previous=False):
 J={}
 for row in csv.reader(open(fn)):
  h=row[0];v=list(map(Q,row[1:]))
  if previous and not(h.startswith('patch_') and v[0]<=1<=v[1]):continue
  if previous:h=h.removeprefix('patch_')
  w=Q('1e-9')*v[2]
  J[h]=[pad(tuple(v[i:i+2]),w) for i in range(2,14,2)]
 assert set(J)=={'parallel','reverse'}
 return J
def common(*p):
 for h in p[0]:
  assert all(max(q[0] for q in xs)<=min(q[1] for q in xs) for xs in zip(*(j[h] for j in p)))
L,M=pick(D/'join0-125.csv'),pick(D/'join0-131.csv');common(L,M)
U,V=pick(D/'join1-125.csv'),pick(D/'join1-131.csv');common(U,V,pick('ifleft74-bridge/gaunt125.csv',True),pick('ifleft74-bridge/raw131.csv',True))
v=json.load(open(D/'verified.json'))
# Conservative decimal upward bound for *generic* spin truncation, independent of a2 source.
E=Q('.00115');tight=Q('1.18e-6')
assert E>Q(str(v['generic_current_loop_log_kss_error'])) and tight>Q(str(v['a2_certified_raw_current_loop_log_kss_error']))
report={}
for h,j in L.items():
 r=pr(j); old=pr(U[h]);ref=r['log_kss']
 g=pad(ref,E); t=pad(ref,tight)
 assert g[1]<0
 report[h]=dict(modes_0_1=conv(r),generic_native_log_kss=list(map(float,g)),tight_native_log_kss=list(map(float,t)),difference_vs_leg_cut_mock_tight=list(map(float,sub(t,old['log_kss']))))
assert report['parallel']['difference_vs_leg_cut_mock_tight'][1]<0 or report['parallel']['difference_vs_leg_cut_mock_tight'][0]>0
Qout=dict(scope='original left 8 odds and all true source marks, aligned source and p1/p2 collinear, 66 left frozen, no full left',loops=list(report),values=report,all_new_raw_6_jets_125_131=True,legacy_six_jet_overlap=True,source_sha={str(D/p):sha256((D/p).read_bytes()).hexdigest() for p in ['join.cpp','join0-125.csv','join0-131.csv','join1-125.csv','join1-131.csv','radial.cpp','verified.json','geometry.json']})
(D/'joined.json').write_text(json.dumps(Qout,indent=2)+'\n')
print(json.dumps(Qout,indent=2))
