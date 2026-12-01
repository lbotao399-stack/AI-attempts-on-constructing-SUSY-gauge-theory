"""Exact centered staircase and rectangular thin-face checks at depth two."""

from itertools import combinations, product


def mul(u, v):
    a, b = abs(u), abs(v)
    sign = -1 if (u < 0) != (v < 0) else 1
    if a == 1 or b == 1:
        return sign*max(a,b)
    if a == b:
        return -sign
    cyc = {(2,3):4,(3,4):2,(4,2):3}
    return sign*cyc[a,b] if (a,b) in cyc else -sign*cyc[b,a]


def inv(u):
    return u if abs(u) == 1 else -u


def step(x, d):
    sign = 1 if d > 0 else -1
    return tuple(v + sign*(j+1 == abs(d)) for j,v in enumerate(x))


def transport(link, x, word, period):
    q = 1
    for d in word:
        other = step(x,d)
        tail = x if d > 0 else other
        u = link(tuple(v % period for v in tail),abs(d)-1)
        q = mul(q,u if d > 0 else inv(u))
        x = other
    return q


def thin(link, period):
    return lambda x,axis: transport(link,tuple(3*v for v in x),[axis+1]*3,period)


def staircase(level, top_side):
    scale = 3**(2-level)
    half = (scale-1)//2
    def link(x,axis):
        base = tuple(((v+half)//scale) % top_side for v in x)
        if (x[axis]+half) % scale != scale-1:
            return 1
        return (2,-3,4,3,-2,-4,1)[(sum((i+1)*v for i,v in enumerate(base))+axis)%7]
    return link


def arbitrary(x, axis):
    return (2,-3,4,-2,-4,3,1)[(sum((i+2)*v for i,v in enumerate(x))+3*axis)%7]


def rectangular_swap_check(link, x, mu, nu, period):
    word = [mu+1]*3+[nu+1]*3+[-mu-1]*3+[-nu-1]*3
    exact = transport(link,x,word,period)
    product_of_faces = 1
    swaps = 0
    for i in range(len(word)):
        for j in range(len(word)-i-1):
            if abs(word[j]) <= abs(word[j+1]):
                continue
            first, second = word[j:j+2]
            start = x
            for a in word[:j]:
                start = step(start,a)
            prefix = transport(link,x,word[:j],period)
            face = transport(link,start,[first,second,-first,-second],period)
            product_of_faces = mul(product_of_faces,mul(mul(prefix,face),inv(prefix)))
            word[j:j+2] = [second,first]
            swaps += 1
    assert transport(link,x,word,period) == 1
    assert exact == product_of_faces
    return exact,swaps


def main():
    count = 0
    for terminal in (1,2):
        for level in (0,1):
            period = terminal*3**(2-level)
            t = thin(staircase(level,terminal),period)
            c = staircase(level+1,terminal)
            for x in product(range(period//3),repeat=4):
                for mu in range(4):
                    assert t(x,mu) == c(x,mu)
                    count += 1
    rectangles = swaps = 0
    for period in (9,3):
        t = thin(arbitrary,period)
        for x in product(range(period//3),repeat=4):
            for mu,nu in combinations(range(4),2):
                rectangle,s = rectangular_swap_check(arbitrary,tuple(3*v for v in x),
                                                      mu,nu,period)
                assert rectangle == transport(t,x,[mu+1,nu+1,-mu-1,-nu-1],period//3)
                rectangles += 1
                swaps += s
    print(f"{count} exact coherent centered staircase thin transports.")
    print(f"{rectangles} exact noncommuting thin faces, {swaps} checked swap plaquettes.")


if __name__ == "__main__":
    main()
