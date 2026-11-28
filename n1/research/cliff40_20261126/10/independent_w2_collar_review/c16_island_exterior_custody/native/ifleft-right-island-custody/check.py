from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from math import factorial as f
import json
top=Path('ifleft-right-p12caps/check.py'); s=top.read_text()
exec(s[:s.rfind('r=Q(1,25000)')])
p=(5,3,4,3); yL=(5,3,4,2); yR=(5,3,3,3); qL=(6,3,4,2); qR=(5,4,3,3)
assert yL in Y and yR in Yr and qL in H and qL not in {u for y,u,S in effective} and qR in QR
for h,q0 in [(yL,qL),(yR,qR)]:
 assert set(nb(h))&(L|R|P)=={p,q0}
 assert len(nb(h))==8 and all(co(h,x)==(1,0)for x in nb(h))
assert [z for z in MYR if qR in nb(z)]==[(5,4,3,4)]
Ymark=(5,4,3,4); _,s1,s2=modes[Ymark]; assert s1==-1 and s2==3
I=[(Q(9,41),Q(40,41)), (Q(105,233),Q(208,233))]
assert all(u*u+v*v==1 for u,v in I)
u,v=(Q(999999,1000001),Q(2000,1000001))
assert u*u+v*v==1 and 2*(1-u)<Q(1,250)**2
# Exactly evaluate the actual marked and portal even integrations on admissible frozen odd controls.
from math import factorial as f
def ff(q,j):
 def t(n): return Q(f(n),f(n-j))*q**(n-j)/Q(4**n*f(n)*f(n+1))
 l=sum(t(n)for n in range(j,41))
 assert 0<=q<=64 and q/Q(4*(42-j)*43)<Q(1,2)
 return l,l+2*t(41)
def shell(p,x):
 q=(6+p[0]+x[0])**2+(p[1]+x[1])**2
 return q,ff(q,0),scalar(d(ff(q,1),ff(q,0)),2*q)
def cross(xs):
 J=[[shell(p,x)for x in xs]for p in I]
 # Likelihood odds ratio and thermal-score difference of the same normalized odds ratio.
 X=d(m(J[0][0][1],J[1][1][1]),m(J[0][1][1],J[1][0][1]))
 Y=sub(sub(J[0][0][2],J[0][1][2]),sub(J[1][0][2],J[1][1][2]))
 assert X[1]<1 or X[0]>1
 assert Y[1]<0 or Y[0]>0
 return X,Y
WL=cross([(Q(1),Q(0)),(Q(-1),Q(0))])
WR=cross([(u,v),(u,-v)])
def mark(v):
 q=50+14*u
 g1=2*s1*v;P0,P1,P2=[ff(q,j)for j in range(3)]
 b=d(P1,P0);c=sub(d(P2,P0),m(b,b))
 return scalar(b,g1),scalar(a(b,scalar(c,q)),2*g1)
A,D=mark(v);assert A[1]<0 and D[1]<0
def o(y):
 return [str(-Q(up(-y[0]))),up(y[1])]
# Frozen controls are not native integrated cell moments; fail closed.
data=dict(native_two_portals={'left':[yL,qL],'right':[yR,qR]},island_reference_u=[str(x[0])for x in I],left_two_state_native_likelihood_odds=o(WL[0]),left_same_row_thermal_odds_derivative=o(WL[1]),right_in_cap_likelihood_odds=o(WR[0]),right_in_cap_thermal_odds_derivative=o(WR[1]),right_marked_even_A_D_for_positive_native_imag=[o(A),o(D)],actual_native_cell_raw_Z_K_S_M='missing',union_certified=False,sha={str(x.relative_to(Path.cwd())if x.is_absolute()else x):sha256(x.read_bytes()).hexdigest()for x in [Path(__file__),top,Path('ifleft-right-p1islands/receipt.json'),Path('native48_orbit_shell_sixth_halves.json')]})
print(json.dumps(data,indent=2))
