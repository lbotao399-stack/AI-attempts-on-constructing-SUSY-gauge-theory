from fractions import Fraction as F

q0,R,s,z=F(3,5),F(4,5),F(4,5),F(1)
assert q0*q0+R*R==1
# Q along +z, m transverse along +x: impact vector is (-q0,-R).
v=(-q0,-R)
assert sum(x*x for x in v)==1
assert s*v[0]==-F(12,25)
assert s*sum(x*x for x in v)==F(4,5)

# Raw centered identities on independent exact two-profile fixtures.
p=(F(1,2),F(1,2))
A=(F(1,4),F(1,6))  # 1/(2q), q=2,3
B=(-F(1,8),-F(1,18))
M=(F(5,4),F(7,6))
def E(x):return sum(p_i*x_i for p_i,x_i in zip(p,x))
def c(x):return tuple(x_i-E(x) for x_i in x)
def prod(x,y):return tuple(a*b for a,b in zip(x,y))
old_d=F(1); old_n=E(A)
def mixed(s):
    nt=E(prod(A,s)); dt=E(s)
    nl=E(tuple(b+a*m for b,a,m in zip(B,A,M))); dl=E(M)
    nlt=E(prod(tuple(b+a*m for b,a,m in zip(B,A,M)),s)); dlt=E(prod(M,s))
    raw=nlt-(dt*nl+dl*nt+dlt*old_n)+2*old_n*dl*dt
    ctr=E(prod(c(B),c(s)))+E(prod(prod(c(A),c(M)),c(s)))
    assert raw==ctr
    return (nt-old_n*dt,raw)
plus=mixed((-F(12,25),F(0)))
minus=mixed((F(12,25),F(0)))
assert mixed((F(0),F(0)))==(0,0)
assert plus==(-F(1,100),F(1,120))
assert minus==tuple(-x for x in plus)
assert old_d==1 and old_n==F(5,24)
print("same D=1, F=5/24; opposed F_t, F_lt:",plus,minus)
print("centered/raw agree; transverse map is isometry")
