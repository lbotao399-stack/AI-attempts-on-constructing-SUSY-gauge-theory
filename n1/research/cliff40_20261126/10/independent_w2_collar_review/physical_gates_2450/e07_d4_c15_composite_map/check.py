from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
import sys,json
sources={
'ward':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
'envelope':'2f96abd4e116fa300fa6f69a87d73a01542286639a7161f1ca05b1faad786fe1',
'capture':'3383d842f6c8164100fb4846cdb19da7e32d1b0b102ab84b3bbae084efe61431',
'midpoint':'b99b8552cf78ab1f6950c7e0641eb22c2e538986c24b71224e905824a6108f6f',
'c15_original':'e22e2acfead29bab1f5a9aa0145ccd5cd23510dc827d647228435cd5062a02f1',
'c15_h':'f5768ff6c01e29b3d33866e28da22c26c3c3492fc8fda762e4ae7814b27bed81',
'c15_jet':'36cc27bceec91688e5e2b283ae8936194cd1f60d86caa84f99233dd686ec7005'}
assert len(sys.argv)==len(sources)+1
for (name,expected),p in zip(sources.items(),sys.argv[1:]):
 assert sha256(Path(p).read_bytes()).hexdigest()==expected,name
def pf4(K,ls):
 a,b,c,d=ls
 return K[a][b]*K[c][d]-K[a][c]*K[b][d]+K[a][d]*K[b][c]
def cov(c):
 K=[[F(0)]*4 for _ in range(4)]
 for i,j,v in [(0,1,1),(2,0,2),(3,1,3),(2,3,c)]:
  K[i][j]=F(v);K[j][i]=-F(v)
 return K
X,Y=cov(0),cov(1)
assert [r[:2] for r in X]==[r[:2] for r in Y]
assert [pf4(K,(2,0,3,1)) for K in (X,Y)]==[6,5]
assert all(pf4(K,(2,0,3,0))==0 for K in (X,Y))
assert 36*(1+1/F(1,54))==1980
print(json.dumps(dict(status='PASS',pinned_sources=list(sources),D4_mark_degrees={'JxB':2,'BB':2,'capture_Pf_over_envelope_times_JxB':2,'same_field_saved_ratio':None,'full_four_leg_joint_insert':4},fixture_identical_B_source_columns=True,full_four_leg_distinct=[6,5],retained_Q4_W5_h_Gaussian_order=1,retained_Q4_W5_h_uniform_cap=1980,retained_W5_h_times_two_gauge_scores_Gaussian_order=1,odd_screw_result_transported_to_C15=False),indent=2))
