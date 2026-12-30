"""Rough.md (R2),(R3),(R11),(R12). Run python3 -I -B rough_checks.py.
Exact quaternion, Taylor and probability-Haar checks. No sampling.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
import sympy as sp

one = (1,0,0,0)
axes = [one] + [tuple(int(j == k) for j in range(4)) for k in range(1,4)]
planes = list(combinations(range(4),2))


def mul(a,b):
    w,x,y,z = a
    r,s,t,u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def inv(a):
    return a[0],-a[1],-a[2],-a[3]


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def norm2(a):
    return sum(x*x for x in a)


def pauli():
    # q=(w,v) means w I - i v.sigma; forward hop uses q v q^{-1}.
    i = sp.I
    p = [sp.eye(2), -i*sp.Matrix([[0,1],[1,0]]),
         sp.Matrix([[0,-1],[1,0]]), -i*sp.diag(1,-1)]
    for a,b in product(range(4), repeat=2):
        assert p[a]*p[b] == sum((x*m for x,m in zip(mul(axes[a],axes[b]),p)),
                                  sp.zeros(2))


def physical():
    # N=4, alpha=4 atan(1/5), lambda=A0*epsilon=4 atan(1/2048).
    # theta=4 alpha-pi in (0,1/16), beta=theta^-3, A0=lambda sqrt(beta).
    assert 16*(Q(1,5)-Q(1,375)) > Q(22,7)
    assert 16*Q(1,5)-Q(314,100) < Q(1,16)
    def rot(j,t):
        return tuple((int(k==0)*(1-t*t)+int(k==j)*2*t)/(1+t*t)
                     for k in range(4))
    h = rot(3,Q(1,5))
    assert mul(mul(h,h),mul(h,h))[3] != 0
    link = {(e,j): mul(rot(j,Q(e,2048)) if j else one,h)
            for e in (-1,1) for j in range(4)}
    assert all(norm2(q)==1 for q in link.values())
    loops = {}
    count = seams = 0
    for x in product(range(4),repeat=4):
        for a,b in planes:
            y, q, sign = list(x), one, 1
            for j,d in ((a,1),(b,1),(a,-1),(b,-1)):
                if d < 0:
                    y[j] = (y[j]-1)%4
                r = link[(-1)**sum(y),j]
                q = mul(q, r if d > 0 else inv(r))
                if y[j] == 3:
                    sign *= -1
                if d > 0:
                    y[j] = (y[j]+1)%4
            key = ((-1)**sum(x),a,b)
            assert y == list(x) and sign == 1 and q == loops.setdefault(key,q)
            assert Q(1,1024)**2 < norm2(diff(q,one)) < Q(1,120)**2
            seams += int(x[a]==3 or x[b]==3)
            count += 1
    assert len(loops)==12 and count==1536 and seams==672
    co_alpha = mul(h,h)[0]
    q = link[1,1]
    first = mul(q,inv(h))
    co_lambda = mul(first,first)[0]
    for e in (-1,1):
        loss = sum(norm2(diff(loops[e,i,j],one)) for i,j in planes)
        assert loss == (2+co_alpha)*(5-4*co_lambda-co_lambda**2)
        p = [loops[e,0,j] for j in (1,2,3)]
        assert all(norm2(diff(mul(u,v),mul(v,u)))>0 for u,v in combinations(p,2))
    print("N=4 Pauli links, B=0: 1536 faces including 672 seam faces;"
          " 12 parity/plane classes, 6 noncommuting pairs")


# Jets through degree six with lambda=A0 epsilon=t, alpha=b*t.
# Coefficients at degree k are polynomials of degree <=k in b.
def jet(j,v):
    return [tuple(Q((-1)**(k//2)*v**k,2**k*factorial(k))*x
                  for x in axes[j if k%2 else 0]) for k in range(7)]


def convolution(a,b):
    return [tuple(map(sum,zip(*(mul(a[j],b[k-j]) for j in range(k+1)))))
            for k in range(7)]


def inner(a,b,k):
    return sum(x*y for j in range(k+1) for x,y in zip(a[j],b[k-j]))


def expansions():
    for b in range(7):  # Exact interpolation, including the mixed terms.
        h = jet(3,b)
        u = {(e,j):convolution(jet(j,e if j else 0),h)
             for e in (-1,1) for j in range(4)}
        for e in (-1,1):
            p = []
            loss = [0]*5
            for i,j in planes:
                q = convolution(u[e,i],u[-e,j])
                q = convolution(q,list(map(inv,u[-e,i])))
                q = convolution(q,list(map(inv,u[e,j])))
                x = axes[i] if i else (0,0,0,0)
                y = axes[j]
                d = diff(x,y)
                # Vector correction (e*b e3 cross d - x cross y)/2.
                m = diff(tuple(e*b*v for v in mul(axes[3],d)),mul(x,y))
                assert q[0]==one and q[1]==tuple(e*z for z in d)
                assert q[2]==(-Q(norm2(d),2),)+tuple(v/2 for v in map(Q,m[1:]))
                for k in range(1,5):
                    loss[k] -= 2*q[k][0]  # squared chord = 2 - Tr
                if not i:
                    p.append(q)
            assert loss == [0,0,9,0,-Q(3,2)*(1+b*b)]
            cols = []
            for q in p:
                adj = []
                for v in axes[1:]:
                    r = convolution([mul(m,v) for m in q],list(map(inv,q)))
                    assert r[0]==v
                    r[0]=diff(r[0],v)
                    adj.append(r)
                cols.append(adj)
            for i,j in product(range(3),repeat=2):
                g = [sum(inner(r[i],r[j],k) for r in cols) for k in range(5)]
                fourth = (-Q(8,3)-b*b*(1+int(i==2))) if i==j else (
                    -e*b if 2 in (i,j) else 0)
                assert g == [0,0,8*int(i==j),0,fourth]
            for i,j in combinations(range(3),2):
                c = list(map(diff,convolution(p[i],p[j]),convolution(p[j],p[i])))
                assert [inner(c,c,k) for k in range(7)] == [
                    0,0,0,0,4,0,-Q(8,3)-(1+int(j!=2))*b*b]
    print("All plaquette jets through order 2, Wilson loss and adjoint frame through 4,"
          " squared commutators through 6; mixed angle terms retained")


def haar():
    # Unit S^3 Haar has radial density 2 sin(phi)^2/pi in eigenangle.
    r = sp.symbols("r", positive=True)
    phi = 2*sp.asin(r/2)
    density = 2*sp.sin(phi)**2*sp.diff(phi,r)/sp.pi
    assert sp.simplify(density-2*r*r*sp.sqrt(1-r*r/4)/sp.pi)==0
    ball = (phi-sp.sin(2*phi)/2)/sp.pi
    assert sp.simplify(sp.diff(ball,r)-density)==0
    assert ball.subs(r,2)==1
    assert sp.series(ball,r,0,7).removeO() == sp.expand((2*r**3/3-r**5/20)/sp.pi)
    V = sp.symbols("V")
    M = 4*V-(V-1)
    assert (-3*M).expand()==-9*V-3 and -M==-3*V-1
    assert (-M+sp.Rational(9,2)*V).expand()==3*V/2-1
    print("Haar chord density, normalized ball through degree 5 and"
          " tree exponents in raw and pressure units passed")


def collective():
    """Every positive link varies on the RIGHT by exp(-i da sigma3/2).
    c,s = cos,sin(lambda/2); u,v = cos,sin(alpha/2).
    The derivative is in common link angle alpha, before cycle rescaling.
    """
    c,s,u,v = sp.symbols("c s u v", real=True)
    circles = sp.groebner([c*c+s*s-1,u*u+v*v-1], c,s,u,v, domain=sp.QQ)
    def same(a,b):
        assert circles.reduce(sp.expand(a-b))[1] == 0
    def da(a):
        return (u*sp.diff(a,v)-v*sp.diff(a,u))/2
    h = (u,0,0,v)
    C, S, Lc = u*u-v*v, 2*u*v, c*c-s*s
    loss_factor = 5-4*Lc-Lc**2
    same(loss_factor, (1-Lc)*(5+Lc))
    stage = {(e,j): ((c,)+(tuple(e*s*x for x in axes[j][1:])) if j else one)
             for e in (-1,1) for j in range(4)}
    links = {k:mul(a,h) for k,a in stage.items()}
    for q in links.values():
        # Hamilton product by the infinitesimal generator on the right.
        for a,b in zip(q,mul(q,axes[3])):
            same(2*da(a),b)
    for e in (-1,1):
        total = trace_half = slope = 0
        for i,j in planes:
            # Full unshortened path before taking any derivatives.
            f = mul(mul(links[e,i],links[-e,j]),
                    mul(inv(links[-e,i]),inv(links[e,j])))
            r2 = sp.expand(2-2*f[0])
            k = mul(inv(stage[e,j]),stage[e,i])
            B = 2*(k[1]**2+k[2]**2)
            same(r2,4*k[3]**2+B*(1+C))
            same(da(r2),-B*S)
            same(da(da(r2)),-B*C)
            total += r2
            trace_half += f[0]  # one Tr/2, once per plane and site
            slope += B
        same(slope,loss_factor)
        same(total,(2+C)*loss_factor)
        same(da(total),-S*loss_factor)
        same(da(da(total)),-C*loss_factor)
        same(trace_half-6,-total/2)
        same(da(trace_half),S*loss_factor/2)
        same(da(da(trace_half)),C*loss_factor/2)
    lam = sp.symbols("lam",real=True)
    f = 5-4*sp.cos(lam)-sp.cos(lam)**2
    assert sp.series(f,lam,0,8).removeO() == 3*lam**2-lam**4/2+lam**6/20
    assert sp.limit(f/(2*lam**2),lam,0) == sp.Rational(3,2)
    print("Collective right angle: 12 exact face formulas and first/second"
          " derivatives; Wilson log acceleration coefficient +3/2")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    pauli()
    physical()
    expansions()
    haar()
    collective()
