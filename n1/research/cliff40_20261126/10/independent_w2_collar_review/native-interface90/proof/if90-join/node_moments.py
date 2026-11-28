from math import comb
from pathlib import Path
from fractions import Fraction as Q
s=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(s[s.index('def add'):s.index('def raw')])
P=Path('if90-join'); N=11
nodes=[]
for j in range(1,N+1):
 a,b=map(Q,(P/f'n{N}-{j:02}.node').read_text().split())
 assert -1<a<=b<1 and b-a<=Q('2.1e-70')
 nodes.append((a,b))
for j in range(N):
 assert max(nodes[j][0],-nodes[N-1-j][1])<=min(nodes[j][1],-nodes[N-1-j][0])
W=[mul((Q(2,N+1),)*2,sub((Q(1),)*2,mul(a,a))) for a in nodes]
assert min(q[0] for q in W)>0
pow=[(Q(1),)*2]*N
for t in range(2*N):
 sums=(Q(0),)*2
 for w,p in zip(W,pow):sums=add(sums,mul(w,p))
 m=t//2
 want=Q(0) if t%2 else Q(comb(2*m,m),(m+1)*4**m)
 assert sums[0]<=want<=sums[1] and sums[1]-sums[0]<Q('1e-65')
 pow=[mul(y,v) for y,v in zip(pow,nodes)]
print('11 actual q nodes: each positive normalized weight; 22 exact Haar moment containments (orders 0–21) at width <1e-65')
