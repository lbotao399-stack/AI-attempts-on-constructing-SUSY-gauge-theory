from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json,sys
sys.set_int_max_str_digits(100000)
p=Path('ifa34-b130-harmonic/receipt.json')
R=json.loads(p.read_text())
P=[[[Q(x)for x in L]for L in A]for A in R['coefficients']]
u=Q(3,5)
G=[[sum(x*u**i for i,x in enumerate(L))for L in A]for A in P]
E=Q(R['relative_physical_tail_bound']); pad=G[0][0]*E/(1-E)
S=Q(4,5)*G[1][0];M=Q(4,5)*G[1][1]
Ugap=Q(24,25)*G[3][0];Tgap=Q(24,25)*G[3][1]
lo=[S-pad,M-pad,Ugap-2*pad,Tgap-2*pad]
assert all(x>0 for x in lo)
print(json.dumps(dict(proved_positive_lower_exact=list(map(str,lo)),lower_approx=list(map(float,lo)),bound='u=3/5: S+, M+, U aligned minus orthogonal, T aligned minus orthogonal',each_raw_absolute_pad=float(pad),relative_true_mass_error=float(E),input_sha=sha256(p.read_bytes()).hexdigest()),indent=2))
