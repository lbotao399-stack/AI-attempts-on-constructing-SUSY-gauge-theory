"""Integer controls for Cubic. Use point brackets and actual signed minors."""
from collections import Counter
from itertools import combinations
from math import prod


def bracket(p, i, q, j):
    # z1^(p-i) z2^i and z1^(q-j) z2^j
    return (p-i)*j-i*(q-j)


def sparse_det(rows):
    # Every row is a list of (coordinate, signed value).
    def rec(i, used):
        if i == len(rows):
            return 1
        z = 0
        for j,c in rows[i]:
            if j not in used:
                sign = (-1)**sum(v>j for v in used)
                z += sign*c*rec(i+1,used+(j,))
        return z
    return rec(0,())


def minor_checks(d):
    E = range(2,d+1)
    a = lambda i,j: bracket(d,i,d+1,j+1)
    z = lambda i: bracket(3,2,d,i)
    count = wrong = 0
    for p in E:
        if p == d-1:
            continue
        # Direct construction from the two selected Taylor coefficients.
        base = {i: [(j,a(i,j)) for j in E if a(i,j) and i+j in (p+1,p+d+1)] for i in E}
        assert not base[p] and all(len(base[i])==1 for i in E if i!=p)
        diag = sparse_det([base[i] for i in E if i!=p])
        assert diag != 0
        for l in E:
            if l==p:
                continue
            m = (p+1-l if p>l else p+d+1-l)
            # A first-order term replaces exactly one row in the cofactor.
            # A surviving minor with the zero row and column both present
            # would need the missing diagonal entry, which the perturbation lacks.
            def coeff(i,j):
                left = [v for v in E if v != j]
                t = 0
                for u in left:
                    if p in left and u!=p:
                        continue
                    v = p+m-u
                    if v==i or v not in E or not a(u,v):
                        continue
                    if i!=p and v!=p:
                        continue
                    mat = [[(w,c) for w,c in (base[r] if r!=u else [(v,a(u,v))]) if w!=i]
                           for r in left]
                    t += sparse_det(mat)
                return (-1)**(i+j)*t
            for i,j in combinations(E,2):
                e = coeff(i,j)*z(j)
                f = coeff(j,i)*z(i)
                expected = 0
                if (i,j) in ((p,l),(l,p)):
                    num = z(l)*a(p,m)*a(m,l)-z(p)*a(m,p)*a(l,m)
                    bot = a(l,m)*a(m,l)
                    assert bot and (diag*num)%bot==0
                    expected = (-1 if p==i else 1)*diag*num//bot
                assert e-f==expected
                wrong += e+f!=expected
                count += 1
    return count,wrong


def pair_checks(d):
    a = lambda i,j: d*(j+1)-(d+1)*i
    z = lambda i: 3*i-2*d
    num = lambda k,l,m: z(l)*a(k,m)*a(m,l)-z(k)*a(m,k)*a(l,m)
    pair = special = opp = 0
    for l,k in combinations(range(2,d+1),2):
        u = k+1-l
        v = d+1+l-k
        assert num(k,l,u)-num(k,l,v)==(l-k)*d*(u-v)*(3*d*(k+l-d)-5*d-7)
        if k==d-1:
            h = d-l
            assert num(k,l,v)==(l-k)*d*((8*h-22)*d-3*h*h+10*h-14)!=0
            special += 1
        elif u==v:
            assert 2*(k+l)!=3*d-4
            opp += 1
        else:
            assert num(k,l,u) or num(k,l,v)
        pair += 1
    return pair,special,opp


def last_lifts(b):
    d = b-1
    total = off = 0
    # Ranks from a mixed product. No rescaling or division is used.
    for size in range(2,b-2,2):
        holes = tuple(range(2,2+size))
        for xs in combinations(range(b+1),size):
            costs = tuple(i+x for i,x in zip(holes,xs))
            best = sum(x*x for x in xs)
            assert len(set(costs))==size
            terms = Counter()
            def add(i,todo,chosen,c):
                if i==len(holes):
                    terms[tuple(sorted(chosen))] += c
                    return
                for t in todo:
                    x = t-holes[i]
                    if not (0<=x<=b) or x in chosen:
                        continue
                    f = bracket(d,holes[i],b,x)
                    j = sum(x<y for y in chosen)
                    add(i+1,todo-{t},chosen+(x,),c*f*(-1)**j)
            add(0,set(costs),(),1)
            assert terms[xs]==prod(bracket(d,i,b,x) for i,x in zip(holes,xs))!=0
            for key,c in terms.items():
                if key!=xs and c:
                    assert sum(x*x for x in key)>best
                    off += 1
            total += 1
    return total,off


if __name__ == "__main__":
    assert __debug__
    adj = [minor_checks(d) for d in range(4,16,2)]
    print("signed cofactor comparisons and unsigned errors",*map(sum,zip(*adj)))
    assert all(w>0 for _,w in adj)
    tests = [pair_checks(d) for d in range(4,202,2)]
    print("pairs exceptional opposite", *map(sum,zip(*tests)))
    lift = [last_lifts(b) for b in (5,7,9,11)]
    print("triangular lifts and larger terms", *map(sum,zip(*lift)))
    # The exception p=d-1 really matters.
    for d in range(4,32,2):
        p=d-1
        assert all(not bracket(d,d,d+1,j+1)
                   for j in range(2,d+1) if d+j in (p+1,p+d+1))
    print("singular false pivot caught",14)
    print("PASS")
