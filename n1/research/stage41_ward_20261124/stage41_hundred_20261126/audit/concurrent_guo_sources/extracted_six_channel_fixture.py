from fractions import Fraction as F
import sympy as s
N=42; t=14
one=(F(1),F(0))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a): return (a[0],-a[1])
h=(F(99,101),F(20,101)); bump=(F(9999,10001),F(200,10001))
assert mul(h,inv(h))==mul(bump,inv(bump))==one
orbit=[mul(h,bump) if j in (1,t+1) else h for j in range(N)]
p=[mul(orbit[(j+1)%N],inv(orbit[j])) for j in range(N)]
assert sum(q!=one for q in p)==4
assert sum(4*(1-q[0]) for q in p)==16*(1-bump[0])
for j in (0,t):
    # Two equally oriented clover leaves at each neighboring time.
    leaves=[p[j],p[j],p[(j-1)%N],p[(j-1)%N]]
    assert sum(2*q[1] for q in leaves)/4==bump[1]
def powers(direction,x):
    val=[0]*N; sign=1
    for _ in range(N):
        val[x]=sign
        y=(x+direction)%N
        if (x,y) in ((0,N-1),(N-1,0)): sign=-sign
        x=y
    return val,sign
# T_{x,x+1}=1, except the seam, and gamma0+ takes the inverse shift.
f,fs=powers(+1,t); b,bs=powers(-1,t)
assert (fs,bs,b[0],f[0])==(-1,-1,1,-1)
g0=s.diag(1,1,-1,-1)
I=s.I
g1=s.zeros(4); g1[:2,2:]=I*s.Matrix([[0,1],[1,0]])
g1[2:,:2]=-I*s.Matrix([[0,1],[1,0]])
B=g0*g1
Y=(b[0]*(s.eye(4)+g0)+f[0]*(s.eye(4)-g0))/4
assert Y==g0/2 and s.trace(g0*B*Y*B)==2
assert 2*bump[1]**2/(16*N**3*(1-bump[0]))==(1+bump[0])/(8*N**3)
print("exact Abelian clovers, four action transitions, thermal seam and spin trace: pass")
