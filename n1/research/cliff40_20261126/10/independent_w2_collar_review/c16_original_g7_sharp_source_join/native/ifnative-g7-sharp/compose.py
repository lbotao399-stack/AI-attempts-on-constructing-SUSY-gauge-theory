from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import factorial
import json
native=Path('ifnative-a34/check.py');s=native.read_text()
exec(s[:s.index('# Load only')])
from fractions import Fraction as Q
from math import factorial as f
gpath=Path('ifnative-g7-sharp/receipt.json');p=json.loads(gpath.read_text())
X=(5,3,6,3);Y=(6,3,6,4);ev=(5,3,6,4)
F0=('even',ev)
assert facA[F0]=={X,Y} and F0 not in [f for f,S in facA.items()if S&extra]
assert sum(bool(co(ev,x)[1])for x in nb(ev))==1 and mm([co(ev,x)for x in nb(ev)if x not in [X,Y]])==[6,-1,1]
x=tuple(map(Q,p['boundary'][str(list(X))]));y=(Q(5,13),Q(12,13),0,0)
assert sum(z*z for z in x)==sum(z*z for z in y)==1
q=(6+x[0]+y[0])**2+sum((a+b)**2 for a,b in zip(x[1:],y[1:]));qs=-2*(x[1]+y[1])
def fd(j):
 def term(n):return Q(f(n),f(n-j))*q**(n-j)/Q(4**n*f(n)*f(n+1))
 v=sum(term(n)for n in range(j,41))
 assert 0<=q<=64 and q/Q(4*(42-j)*43)<Q(1,2)
 return (v,v+2*term(41))
z0,d0,d1=[fd(j)for j in range(3)]
z,k,s,sk=z0,scalar(d0,2*q),scalar(d0,qs),scalar(a(d0,scalar(d1,q)),2*qs)
Z,K,S,M=[tuple(map(Q,r))for r in p['true_Z_K_S_M']]
assert S==M==(0,0) and K[0]>0 and s[1]<0
cross=m(K,s);out=[m(Z,z),a(m(K,z),m(Z,k)),m(Z,s),a(cross,m(Z,sk))]
assert cross[1]<0 and out[-1][1]<0
print(json.dumps(dict(scope='directed raw assembly of complete G7 enclosure and actual source-bearing core even only; original X and Y remain fixed arguments, no G7 factor duplicated',marked_even=ev,existing_frontier_odd=X,other_core_odd=Y,physical_source_n=[1,0,0],Y_boundary=list(map(str,y)),actual_J_raw_intervals_approx=[list(map(float,row))for row in out],native_K_G7_S_core_cross_approx=list(map(float,cross)),source_probe_still_conditioned=True,complete_A34=False,sha={str(f.relative_to(Path.cwd())if f.is_absolute()else f):sha256(f.read_bytes()).hexdigest()for f in [Path(__file__),gpath,native]}),indent=2))
