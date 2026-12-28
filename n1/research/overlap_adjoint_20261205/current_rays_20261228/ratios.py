"""Check the four triangular blocks using finite Taylor tables over the integers."""
from collections import defaultdict
from math import gcd
assert __debug__


def layer(n):
    return [(i, n-i) for i in range(n+1)]


def mon(a, b):
    return {(a,b): 1}


def add(*terms):
    ans = defaultdict(int)
    for m, p in terms:
        for key, v in p.items():
            ans[key] += m*v
    return {k:v for k,v in ans.items() if v}


def mul(p, q):
    ans = defaultdict(int)
    for (a,b), v in p.items():
        for (u,w), t in q.items():
            ans[(a+u,b+w)] += v*t
    return dict(ans)


def d(p, i):
    return {(a-(i==0),b-(i==1)): (a,b)[i]*t
            for (a,b), t in p.items() if (a,b)[i]}


def curl(J):
    return add((1,d(J[0],1)),(-1,d(J[1],0)))


def grad(p):
    return d(p,0),d(p,1)


def act(g, p):
    return add((1,mul(d(g,0),d(p,1))),(-1,mul(d(g,1),d(p,0))))


def vary(g, a, J):
    # A covector of polynomials, dual to the free J coefficient slots.
    # Calculate 2*(D k+k D) from the two substitutions separately.
    C = curl(J)
    lift = add((1,mul(d(g,0),J[1])), (-1,mul(d(g,1),J[0])), (-1,mul(g,C)))
    return tuple(add((2*a,mul(d(g,i),C)), (a,mul(g,d(C,i))), (2,d(lift,i)))
                 for i in range(2))


def rank(cols):
    piv = {}
    for v in cols:
        while v:
            t = min(v)
            if t not in piv:
                piv[t] = v
                break
            u = piv[t]
            k = gcd(u[t], v[t])
            v = add((u[t]//k,v),(-v[t]//k,u))
    return len(piv)


def probe():
    chain = directions = fields = 0
    for l in range(33):
        basis = [mon(*x) for x in layer(l)]
        assert rank(curl(J) for p in basis for J in ((p,{}),({},p))) == l
        full = [mon(*x) for x in layer(l+1)]
        for degree in (2,3,4):
            for ab in layer(degree):
                g = mon(*ab)
                for p in basis:
                    # Evaluate the two scalar channels using J=g_i B+g B_i/2.
                    Jr = tuple(add((2,mul(d(g,i),p)),(1,mul(g,d(p,i))))
                               for i in range(2))
                    assert curl(Jr) == act(g,p)
                    fields += 1
                    for J in ((p,{}),({},p)):
                        for a in (0,1,2,3,-1):
                            V = vary(g,a,J)
                            assert curl(V) == add((a,act(g,curl(J))))
                            chain += 1
                for x in full:
                    for a in (0,1,2,3,-1):
                        assert vary(g,a,grad(x)) == grad(add((2,act(g,x))))
                        directions += 1
    print("layers 0..32 scalar",fields,"curl",chain,"gradient",directions)


def spans():
    # Compute the common kernel, not the sum of individual ranks.
    for l in range(65):
        gs = [mon(3,0),mon(0,3)]
        cols = [{(i,*k):v for i,g in enumerate(gs) for k,v in act(g,mon(*x)).items()}
                for x in layer(l)]
        assert rank(cols) == (l+1 if l else 0)
    print("paired scalar ranks through 64 OK")
    # At rho=5/2 the direct test on unsplit one-forms really fails.
    # 2*vary(5/2) is the sum of the two tests at 2 and 3.
    J = mon(0,1),add((-1,mon(1,0)))
    assert curl(J)=={(0,0):2}
    for ab in layer(3):
        g = mon(*ab)
        u,v = vary(g,2,J),vary(g,3,J)
        assert any(u)
        assert all(not add((1,x),(1,y)) for x,y in zip(u,v))
    print("exceptional linear one-form at 5/2 detected")
    count = 0
    costs = [0]
    for d in range(1,81):
        for i in layer(d):
            costs.append(costs[-1]+d)
    for r in range(1,len(costs)-1):
        for j in range(costs[r],costs[r+1]-2):
            assert j > r+1
            count += 1
    print("target costs strictly beyond constant monomials",count)


if __name__ == "__main__":
    probe()
    spans()
    print("PASS")
