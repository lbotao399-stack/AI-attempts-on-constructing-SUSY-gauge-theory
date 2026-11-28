import contextlib,io,runpy,sys,json
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from math import ceil
f=Path('middle-directed.py')
assert sha256(f.read_bytes()).hexdigest()==Path('middle-directed.pinned.sha256').read_text().strip()
sys.argv=[str(f)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()): a=runpy.run_path(str(f),run_name='__main__')
c=a['c']; R=a['RR']+a['T1']; L=a['LL']+a['T0'];K=c['batch'](R,L)
I,ol,lo,sqr=c['I'],c['ol'],c['lo'],c['sqr']
def at(i,j):return K[3*i][3*j]
v=[]
for i in range(16):
 sr=sum((sqr(at(i,j)) for j in range(16)),I(0))
 z=at(i,i).real+sr
 v.append([float(lo(at(i,i).real)),float(ol(sr)),float(ol(z)),str(ol(z))])
cap=sum(max(F(0),F(z[-1])) for z in v)
# Full 48-port matrix Frobenius uses Delta_i=I-R_i and exact T_i in [0,4].
# sqrt(det M) <= [1+ 8 sum max(0,k_ii+s_i) / 48]^12.
P=(1+cap/6)**12
out=dict(status='FULL_FOUR_PORT_SHARED_REFERENCE_FROBENIUS',diag_row_bounds=v,uniform_Pf_ratio_upper=str(P),uniform_Pf_ratio_upper_display=float(P))
print(json.dumps(out))
