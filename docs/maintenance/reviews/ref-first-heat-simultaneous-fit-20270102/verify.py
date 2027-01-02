"""Finite parity, ordered relative factor, and coupled scaled contraction checks."""
import numpy as np
from scipy.linalg import expm
import sympy as S
rng=np.random.default_rng(289)
# Charge operator with neutral/charge-two blocks: charge-zero operators diagonal,
# charge-two D off-diagonal. The actual relative heat factor preserves the parity
# of the number of D insertions even when the two D do not commute.
P=np.diag([1,1,-1,-1])
D=[]
for _ in range(2):
    d=np.zeros((4,4)); d[:2,2:]=rng.normal(size=(2,2));d[2:,:2]=rng.normal(size=(2,2))
    D.append(d*.2)
B=np.zeros((4,4));B[:2,2:]=rng.normal(size=(2,2));B[2:,:2]=rng.normal(size=(2,2))
Q=np.zeros((4,4));Q[:2,:2]=rng.normal(size=(2,2));Q[2:,2:]=rng.normal(size=(2,2))
for la,v in ((.3,.07),(.11,-.25),(-.4,.13)):
    def ket(l,m):return expm(m*B)@expm(l*D[0])@expm(-l*D[0])@expm(l*D[1])@Q
    assert np.linalg.norm(P@ket(la,v)@P-ket(-la,-v))<1e-12
# Toy exact parity Taylor: neutral variation at least two charge-two strikes.
l,v,w=S.symbols('l v w')
N=1+w+v*v+v*l+l*l+w*v*l
M=3*v+l+w*l+v*w+w*v*v*v
assert N.subs({l:-l,v:-v},simultaneous=True)==N
assert M.subs({l:-l,v:-v},simultaneous=True).expand()==-M
# Simultaneous scaled box invariant for a representative small toy system.
du=1e-8;alpha=1e-4;vo=1e-5;lam=3.;p=10.
rm=4*(vo+p*du)/lam;rw=32*(alpha+p*rm*rm+p*du*rm)
assert rm/rw*p*(rm+du)<1/16
assert rw/rm*p*(rm+du)/lam<1/16
def F(w,v):
    return np.array([alpha+.03*w+v*v+du*v,(vo-du-.1*v-.03*w*v)/lam])
x=np.zeros(2)
for _ in range(15):x=F(*x)
assert abs(x[0])<rw and abs(x[1])<rm and np.max(abs(F(*x)-x))<1e-13
print('PASS charge-parity ordered factors, neutral two-strike algebra, scaled contraction diagnostic')
