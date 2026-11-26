"""Exact covariant-difference and free-symbol checks (Python 3, stdlib only)."""
from fractions import Fraction as F
from itertools import product

L = 4
sites = list(product(range(L), repeat=2))
e = (1, 0, 0, 0)
zero = (0, 0, 0)
axes = (0, 1)  # Physical axes 1 and 3.
color = (1, 0, 0)
links = {((0, 0), 0): (F(3, 5), F(4, 5), 0, 0),
         ((1, 1), 1): (F(3, 5), 0, F(4, 5), 0)}

def add(x, y):
    return tuple(a+b for a, b in zip(x, y))

def scale(a, x):
    return tuple(a*b for b in x)

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))

def mul(q, r):
    a, x = q[0], q[1:]
    b, y = r[0], r[1:]
    return (a*b-dot(x,y), *add(add(scale(a,y),scale(b,x)),cross(x,y)))

def inv(q):
    return (q[0], *scale(-1,q[1:]))

def step(x, mu, s):
    y = list(x)
    y[mu] = (y[mu]+s) % L
    y = tuple(y)
    u = links.get((x if s==1 else y, mu),e)
    return y, u if s==1 else inv(u)

def clover(x):
    out = zero
    for mu, s, nu, t in [(0,1,1,1),(1,1,0,-1),(0,-1,1,-1),(1,-1,0,1)]:
        y, h = x, e
        for ax, eps in ((mu,s),(nu,t),(mu,-s),(nu,-t)):
            y, u = step(y, ax, eps)
            h = mul(h,u)
        assert x == y and mul(h,inv(h)) == e
        out = add(out,h[1:])
    return scale(F(1,4),out)

def shifted(f, b, mu, eps, x, adjoint):
    y, u = step(x,mu,eps)
    s = -1 if b[mu] and not 0 <= x[mu]+eps < L else 1
    return (scale(s,mul(mul(u,(0,*f[y])),inv(u))[1:]) if adjoint else s*f[y])

def midpoint(f, b, mu, difference=True, adjoint=True):
    out = {}
    for x in sites:
        u = shifted(f,b,mu,1,x,adjoint)
        v = shifted(f,b,mu,-1,x,adjoint)
        s = -1 if difference else 1
        out[x] = scale(F(1,2),add(u,scale(s,v))) if adjoint else (u+s*v)*F(1,2)
    return out

def check(f, b, alpha, beta):
    boundary = tuple(a ^ b for a,b in zip(alpha,beta))
    df = [midpoint(f,alpha,i) for i in axes]
    af = [midpoint(f,alpha,i,False) for i in axes]
    db = [midpoint(b,beta,i) for i in axes]
    j = [{x:dot(f[x],db[i][x]) for x in sites} for i in axes]
    dj = [midpoint(j[1-i],boundary,i,adjoint=False) for i in axes]
    dd = [midpoint(db[1-i],beta,i) for i in axes]
    adb = [midpoint(db[1-i],beta,i,False) for i in axes]
    naive, div, comm = {}, {}, {}
    for x in sites:
        for i in axes:
            assert dj[i][x] == dot(df[i][x],adb[i][x])+dot(af[i][x],dd[i][x])
        naive[x] = dot(df[0][x],db[1][x])-dot(df[1][x],db[0][x])
        div[x] = dj[0][x]-dj[1][x]
        comm[x] = dot(f[x],add(dd[0][x],scale(-1,dd[1][x])))
        rem = [dot(df[i][x],add(adb[i][x],scale(-1,db[1-i][x])))
               +dot(add(af[i][x],scale(-1,f[x])),dd[i][x]) for i in axes]
        assert div[x] == naive[x]+comm[x]+rem[0]-rem[1]
    return tuple({x:v for x,v in f.items() if v} for f in (naive,div,comm))

b = {x:clover(x) for x in sites}
naive, div, comm = check(dict.fromkeys(sites,color),b,(0,0),(0,0))
assert naive == {(1,1):F(-8,125)}
assert div == {(0,2):F(8,125),(2,2):F(-8,125)}
assert sum(comm.values()) == F(8,125)
# Test all periodic/antiperiodic product signs, with nonconstant fields.
for a,c in product(list(product((0,1),repeat=2)),repeat=2):
    check({(x,y):(x+y,x-y,x*y) for x,y in sites},
          {(x,y):(x*x,y*y,1+x*y) for x,y in sites},a,c)

# Exact Gaussian integer operations for pi/2 modes on 4^3 x 6.
def chiral(k):
    s = [0,1,0,-1]
    v = [s[x%4] for x in k]
    return (v[0],v[1]),(v[2],v[3])

def cmul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c

def wedge(k,q):
    u,v=chiral(k)
    x,y=chiral(q)
    return add(cmul(v,x),scale(-1,cmul(u,y)))

q = (1,0,1,0)
rows = []
for p in [(1,0,0,1),(-1,0,0,1)]:
    # q and p satisfy e^(iL_j k_j)=+1 and (-1)^(j==4), respectively.
    volume = (4,4,4,6)
    assert all((L_j*v)%4==0 for L_j,v in zip(volume,q))
    assert [(L_j*v)%4 for L_j,v in zip(volume,p)] == [0,0,0,2]
    wN,wD = wedge(p,q),wedge(add(p,q),q)
    rows.append((wD,add(wN,scale(-1,wD))))
assert rows == [((1,1),(-2,0)),((1,1),(0,0))]
assert add(cmul(rows[0][0],rows[1][1]),
           scale(-1,cmul(rows[0][1],rows[1][0]))) == (2,2)
print("Exact compact-link product rule, thermal signs, and rank-two matching test passed.")
