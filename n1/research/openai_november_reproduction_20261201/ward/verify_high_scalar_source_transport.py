"""Exact rational test of the scalar split and literal AP two-arc contacts."""
from fractions import Fraction as F
from random import Random

d = 4
r = Random(142)
zero = [[F(0)] * d for _ in range(d)]
def diag(a):
    return [[F(a[i]) if i == j else F(0) for j in range(d)] for i in range(d)]
def add(a,b):
    return [[u+v for u,v in zip(x,y)] for x,y in zip(a,b)]
def scale(a,t):
    return [[u*t for u in row] for row in a]
def mm(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
def word(*fs):
    y = diag([1]*d)
    for f in fs:
        y = mm(y,f)
    return y
def trace(a):
    return sum(a[i][i] for i in range(d))
def transpose(a):
    return list(map(list, zip(*a)))
def mat(odd):
    return [[F(r.randrange(-3,4), r.randrange(1,5)) if (i-j)%2==odd else F(0)
             for j in range(d)] for i in range(d)]
def bracket(a,b):
    return add(word(a,b),scale(word(b,a),-1))
def contact(H,A):
    return scale(add(word(H,A),word(A,H)), F(1,2))

checks = 0
nonzero = 0
for _ in range(16):
    l = [F(v) for v in r.sample(range(1,12),d)]
    X = diag([v**2 for v in l])
    Q = diag(l)
    H = mat(0)
    H = scale(add(H,transpose(H)),F(1,2))
    H = [[H[i][j] if max(l[i]/l[j],l[j]/l[i])>F(3,2) else F(0)
          for j in range(d)] for i in range(d)]
    E = word(Q,H,Q)
    C = [[E[i][j]/(l[j]**2-l[i]**2) if i!=j else F(0) for j in range(d)] for i in range(d)]
    B = [[H[i][j]*(l[i]**2+l[j]**2)/(2*(l[i]**2-l[j]**2)) if i!=j else F(0)
          for j in range(d)] for i in range(d)]
    assert bracket(C,X)==E and transpose(C)==scale(C,-1)
    a0,b0 = mat(1),mat(1)
    A, B0 = word(Q,a0,Q),word(Q,b0,Q)
    DA,DB = word(Q,contact(H,a0),Q),word(Q,contact(H,b0),Q)
    CA,CB = bracket(C,A),bracket(C,B0)
    RA,RB = word(Q,bracket(B,a0),Q),word(Q,bracket(B,b0),Q)
    assert add(DA,scale(CA,-1))==RA and add(DB,scale(CB,-1))==RB
    checks += 4
    for N in (6,9,12):
        for t in (N//3 - 1,N//3,N//3 + 1):
            for a,b in ((t-1,N-t-1),(N-t-1,t-1)):
                def xp(n):
                    return diag([v**(2*n) for v in l])
                def dif(n):
                    v=zero
                    for j in range(n):
                        v=add(v,word(xp(j),E,xp(n-1-j)))
                    return v
                assert dif(a)==bracket(C,xp(a)) and dif(b)==bracket(C,xp(b))
                bulk=trace(add(word(dif(a),A,xp(b),B0),word(xp(a),A,dif(b),B0)))
                moved=-trace(add(word(xp(a),CA,xp(b),B0),word(xp(a),A,xp(b),CB)))
                assert bulk==moved
                with_contact=bulk+trace(add(word(xp(a),DA,xp(b),B0),word(xp(a),A,xp(b),DB)))
                assert with_contact==trace(add(word(xp(a),RA,xp(b),B0),word(xp(a),A,xp(b),RB)))
                assert trace(dif(N))==0
                checks += 5
                nonzero += int(with_contact!=0)
assert nonzero > 0
print(f"{checks} exact rational checks; nonzero full high-scalar/contact cases = {nonzero}")
