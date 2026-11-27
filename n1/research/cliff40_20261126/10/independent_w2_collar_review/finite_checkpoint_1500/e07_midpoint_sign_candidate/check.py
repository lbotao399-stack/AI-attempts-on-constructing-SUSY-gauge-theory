from pathlib import Path
from fractions import Fraction as F
import sys,hashlib,json
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
sha=hashlib.sha256((p/'ward_sample.py').read_bytes()).hexdigest()
assert sha=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
sys.path.insert(0,str(p))
from ward_sample import GAMMA as G, BIVECTOR
import numpy as np
C=G[0]@G[2]; Q=-C@G[0]
assert np.array_equal(-G[0].T@C,-Q)
for L in BIVECTOR[3:]:
    assert np.array_equal(L.T@C,-C@L)
    assert np.array_equal(L.conj()@Q,Q@L)
b=F(5,4); a=F(1,4); n=6; r=3
# First Gaussian inverse column via finite geometric expansion of AP cyclic shift.
dy=b**n+a**n
P=[F(0)]*n
for k in range(n):
    v=((-k)%n)
    P[v]=(1 if k==0 else -1)*b**(n-1-k)*a**k/dy
assert [b*P[i]-a*(P[i+1] if i+1<n else -P[0]) for i in range(n)]==[1,0,0,0,0,0]
trace=b**r*a**r/(b*dy)
assert P[r]<0 and -P[r]==trace>0
print(json.dumps(dict(status='PASS',native_spin_sha=sha,swapped_odd=True,sink_first=str(P[r]),ascending_coherent=str(trace),scope='exact spin/ordering controls, no gauge measurement'),indent=2))
