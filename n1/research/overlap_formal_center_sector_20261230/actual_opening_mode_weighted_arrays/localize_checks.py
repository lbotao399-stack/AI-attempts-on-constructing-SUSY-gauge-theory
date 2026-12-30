"""Exact diagnostics for Localize.md. Run python3 -I -B localize_checks.py.
The path comparisons use rational SU(2) matrices in quaternion notation.
The finite projection tests exercise the algebra, not realizability as links.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm, prod


def mul(a,b):
    w,x,y,z = a
    r,s,t,u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def sqdiff(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))


def step(x,k):
    i = abs(k)-1
    return x[:i]+(x[i]+(1 if k>0 else -1),)+x[i+1:]


@lru_cache(None)
def word(o,v):
    return tuple(k for _,_,k in sorted(
        (Q(j,abs(d)),i,i+1 if d>0 else -(i+1))
        for i,(a,b) in enumerate(zip(o,v)) for d in (b-a,)
        for j in range(1,abs(d)+1)))


T = 2048
D = T*T+1


def hop(x,k):
    if k < 0:
        a,*b = hop(step(x,k),-k)
        return (a,)+tuple(-w for w in b)
    y = (sum((i+1)*w for i,w in enumerate(x))+k)%3
    return (T*T-1,)+tuple(2*T*(-1)**(sum(x)%2) if j==y else 0 for j in range(3))


def transport(o,w):
    a = (1,0,0,0)
    for k in w:
        a = mul(a,hop(o,k))
        o = step(o,k)
    return o,a


def paths():
    sites = list(product(range(-1,2),repeat=4))
    uses = Counter()
    count = paid = nonzero = 0
    for o,v in product(sites,repeat=2):
        for j in range(4):
            if v[j]==1:
                continue
            u = step(v,j+1)
            a,b,k = (v,u,j+1) if v[j]>=o[j] else (u,v,-j-1)
            current = list(word(o,a)) + [k]
            goal = list(word(o,b))
            end,p = transport(o,current)
            end2,q = transport(o,goal)
            assert end == end2 == b and len(current)==len(goal)
            faces = set()
            total = 0
            for i,event in enumerate(goal):
                if current[i]==event:
                    continue
                assert event==k
                h = current.index(k,i)
                while h>i:
                    z = transport(o,current[:h-1])[0]
                    l = current[h-1]
                    assert abs(l)!=abs(k)
                    base = step(z,k) if k<0 else z
                    if l<0:
                        base = step(base,l)
                    face = (base,abs(l))
                    assert face not in faces
                    faces.add(face)
                    # Site is near the segment at the non-j event time.
                    m = abs(l)-1
                    t = Q(abs(z[m]-o[m])+1,abs(b[m]-o[m]))
                    assert max(abs(r+s*t-r*t-f)
                               for r,s,f in zip(o,b,base)) <= 2
                    uses[v,j,face] += 1
                    loss = sqdiff(transport(z,(l,k))[1],transport(z,(k,l))[1])
                    assert loss*120**2 < D**4
                    total += loss
                    current[h-1:h+1] = k,l
                    h -= 1
            assert current == goal
            # Chord difference of the two paths, by triangle and Cauchy.
            assert sqdiff(p,q)*D**4 <= len(faces)*total*D**(2*len(goal))
            count += 1
            paid += len(faces)
            nonzero += int(p!=q)
    assert count==17496 and nonzero>0
    assert max(uses.values()) <= len(sites)
    print(f"Digital frames: {count} root/edge tests, {paid} plaquette swaps,"
          f" {nonzero} nonzero path errors")


def kernels():
    for n in (4,6,8):
        def norm(v):
            return max(min(i%n,(-i)%n) for i in v)
        den = lcm(*range(1,n//2+2))**3
        k = {v:den//(1+norm(v))**3 for v in product(range(n),repeat=4)}
        for y in combinations_with_replacement(range(n//2+1),4):
            val = sum(t*k[tuple((a-b)%n for a,b in zip(y,v))]
                      for v,t in k.items())
            assert val*(1+norm(y))**2 <= 128*den**2
        for r in range(1,n//2+1):
            assert sum(t for v,t in k.items() if norm(v)<=r) <= 81*r*den
            assert sum(t*t for v,t in k.items() if norm(v)>=r)*r*r <= 128*den**2
    print("Periodic convolution and square tails on sides 4,6,8 passed")


def frames():
    import sympy as sp
    # Real principal planes with quaternionic doubling. Test both orientations,
    # the balanced case, and zero or tied positive minima.
    I = sp.eye(8)
    for excess,zero in product((-1,0,1),(False,True)):
        s,c = ((0,1) if zero else (sp.Rational(3,5),sp.Rational(4,5)))
        p = s*I[:,0]+c*I[:,4]
        q = I[:,1] if zero else s*I[:,1]+c*I[:,5]
        a = p.row_join(q).row_join(I[:,2])
        if excess>=0:
            a = a.row_join(I[:,3])
        if excess>0:
            a = a.row_join(I[:,6])
        # Add an orthogonal hard partner and a unit line, including
        # the mate of the selected direction at a positive tie.
        uh = (q if zero else (4*p-3*q)/5).row_join(I[:,2])
        zh = (I[:,1] if zero else (4*I[:,0]-3*I[:,1])/5).row_join(I[:,2])
        u = p if zero else (3*p+4*q)/5
        z = I[:,0] if zero else (3*I[:,0]+4*I[:,1])/5
        if excess>0:
            u = u.row_join(I[:,6])
        if excess<0:
            z = z.row_join(I[:,3])
        p = a*a.T
        q = I[:,:4]*I[:,:4].T
        d = q*p+(I-q)*(I-p)
        u,z,d = [sp.kronecker_product(v,sp.eye(2)) for v in (u,z,d)]
        m = z.T*u
        assert d*u == z*m and d.T*z == u*m.T
        assert d*d.T==d.T*d
        swap = sp.kronecker_product(sp.Matrix([[0,1],[1,0]]), sp.eye(d.rows))
        ds = swap*sp.diag(d,d.H)
        assert ds == ds.H and swap*swap == sp.eye(ds.rows)
        uh,zh = (sp.kronecker_product(v,sp.eye(2)) for v in (uh,zh))
        assert u.H*uh == sp.zeros(u.cols,uh.cols)
        assert z.H*zh == sp.zeros(z.cols,zh.cols)
        for right,left in ((u,z),(uh,zh)):
            y = sp.diag(right,left)
            b = left.H*right
            mix = sp.zeros(y.cols)
            mix[right.cols:,:right.cols] = b
            mix[:right.cols,right.cols:] = b.H
            assert y.H*y == sp.eye(y.cols) and ds*y == y*mix
            if b != sp.zeros(*b.shape):
                assert sp.diag(d,d.H)*y != y*mix
        slots = sorted([sp.sqrt(t) for t,n in (d.T*d).eigenvals().items()
                        for _ in range(n//2)])
        h = abs(excess)
        assert slots[h]==slots[h+1]==s
        assert prod(slots[h:])==s*s*prod(slots[h+2:])
        assert prod(slots[h+1:])==s*prod(slots[h+2:])
        assert prod(slots[h+2:])>0
    print("Paired restrictions: 6 tied/zero and orientation cases, 12 block equations passed")


def dyadic():
    # The trace-ideal step of (LZ13), with an asymmetric complex inverse.
    import sympy as sp
    i = sp.I
    x = sp.Matrix([[0,1+i,1],[5,1,-4*i],[2*i,3-i,1]])
    weights = [sp.diag(1,2,3),sp.diag(1,3,2),sp.diag(2,1,2)]
    w2 = sum((k*k for k in weights),sp.zeros(3))
    def hs2(y):
        return (y.H*y).trace().expand()
    assert (w2*x.H*w2*x).trace().expand() == sum(
        hs2(f*x*e) for f,e in product(weights,repeat=2))
    # Arbitrary rational window masses, including empty slots, ties,
    # concentration on diagonal and mixed marks. Check both array norms.
    count = 0
    for data in product((Q(0),Q(1,3),Q(1)), repeat=6):
        rows = [data[:3],data[3:]]
        j = sum(2**l*sum(m*m for m in row) for l,row in enumerate(rows))
        vals = [[sum(2**l*row[a]*row[b] for l,row in enumerate(rows))
                 for a in range(3)] for b in range(3)]
        assert sum(vals[k][k] for k in range(3)) == j
        assert sum(v*v for row in vals for v in row) <= j*j
        count += 1
    print(f"Weighted inverse trace identity and {count} dyadic array cases passed")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by removing -O.")
    paths()
    kernels()
    frames()
    dyadic()
