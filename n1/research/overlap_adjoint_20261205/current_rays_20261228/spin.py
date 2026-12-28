"""Integer minor witnesses for all derivative spins on the scalar axis.

Usage: python3 -I -B -W error spin.py
Standard library. No source files, random choices or external algebra package.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from math import factorial, gcd, prod


def exterior_words():
    # The nine other letters cost at least 2+6+12.
    alphabet = [(a,n-a) for n in range(1,9) for a in range(n+1)]
    by_spin = defaultdict(list)

    def extend(w, k, left):
        take = 10-len(w)
        if take == 0:
            if left == 0:
                j = sum(a for a,b in w)-14
                if j >= 0:
                    by_spin[j].append(tuple(sorted(w)))
            return
        for i in range(k,len(alphabet)-take+1):
            if sum(a+b for a,b in alphabet[i:i+take]) > left:
                break
            extend(w+[alphabet[i]],i+1,left-sum(alphabet[i]))

    extend([],0,28)
    return {k:tuple(sorted(v)) for k,v in by_spin.items()}


def coefficients(w):
    """Exterior expansion by all perfect matchings, starting at the left end."""
    values = defaultdict(int)

    def visit(letters, key, q):
        if not letters:
            values[tuple(sorted(key))] += q
            return
        a,b = letters[0]
        for i in range(1,len(letters)):
            x,y = letters[i]
            d = a*y-b*x
            if d:
                visit(letters[1:i]+letters[i+1:],key+[(a+x-1,b+y-1)],
                      q*d*(-1)**(i-1))

    visit(w,[],1)
    for k,c in values.items():
        if c:
            assert len(k)==5 and sum(a+b for a,b in k)==18
            yield k,c*prod(factorial(n) for n in Counter(k).values())


def lower(w):
    for i,(a,b) in enumerate(w):
        if a:
            z = a-1,b+1
            if z not in w:
                r = w[:i]+w[i+1:]
                k = sum(x<z for x in r)
                yield r[:k]+(z,)+r[k:], (b+1)*(-1)**abs(k-i)


def primitive(v):
    g = gcd(*v.values()) if v else 1
    if g == 1:
        return v
    return {i:a//g for i,a in v.items()}


def add_column(pivots, raw):
    v = primitive(raw)
    while v:
        k = min(v)
        if k not in pivots:
            pivots[k] = v
            return k
        a,b = v[k],pivots[k][k]
        g = gcd(a,b)
        x,y = b//g, a//g
        u = {i:c*x for i,c in v.items()}
        for i,c in pivots[k].items():
            d = u.get(i,0)-y*c
            if d:
                u[i] = d
            else:
                u.pop(i,None)
        v = primitive(u)
    return None


def check():
    groups = exterior_words()
    assert len(groups[0])==358
    cert = sha256()
    mult = []
    for j in range(max(groups)+1):
        words = groups.get(j,())
        ids = {w:i for i,w in enumerate(words)}
        pivots = {}
        fingerprints = []
        def enter(name,v):
            k = add_column(pivots,v)
            if k is not None:
                cert.update(f"{j} {k} {name} {pivots[k][k]}\n".encode())
                fingerprints.append(name)
        nxt = groups.get(j+1,())
        for w in nxt:
            enter(("down",w),{ids[y]:d for y,d in lower(w)})
        assert len(pivots)==len(nxt)
        rows = defaultdict(dict)
        for w in words:
            for key,n in coefficients(w):
                rows[key][ids[w]] = n
        for u in sorted(rows,key=lambda u:(len(rows[u]),u)):
            enter(("product",u),rows[u])
        dim = len(pivots)-len(nxt)
        mult.append(dim)
        init = len(fingerprints)-dim
        assert init==len(nxt)
        print("j",j,"weight",len(words),"lowering",len(nxt),
              "products",len(rows),"rank",len(pivots),"copies",dim,flush=True)
    print("central",sum(mult),"all weights",sum(m*(2*j+1) for j,m in enumerate(mult)))
    print("product invariants",mult[0],"multiplicities",mult)
    print("integer pivots",cert.hexdigest())
    assert sum(mult)==218
    print("PASS")


if __name__ == "__main__":
    check()
