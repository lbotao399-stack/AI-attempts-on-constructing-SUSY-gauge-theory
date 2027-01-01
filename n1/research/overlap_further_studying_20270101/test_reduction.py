"""Exact test of separated row change, cancellation and two indirect drops."""
from fractions import Fraction as F


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True))
             for col in zip(*b,strict=True)] for row in a]


def sub(a,b):
    return [[x-y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]


def block(a,rows,cols):
    return [[a[i][j] for j in cols] for i in rows]


def ident(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    table = [list(map(F,row))+e for row,e in zip(a,ident(n),strict=True)]
    for i in range(n):
        j = next(j for j in range(i,n) if table[j][i])
        table[j],table[i] = table[i],table[j]
        v = table[i][i]
        table[i] = [c/v for c in table[i]]
        for k in range(n):
            if k!=i:
                scale = table[k][i]
                table[k] = [c-scale*d for c,d in zip(table[k],table[i],strict=True)]
    return [r[n:] for r in table]


def reduce_flux(ordinary,current,C,B,H):
    q = mul(inv(ordinary),current)
    assert not any(map(any,mul(q,q)))
    a = block(q,B,C)
    s = mul(inv(a),block(q,B,H))
    k = sub(block(q,H,H),mul(block(q,H,C),s))
    v = ident(len(q))
    section = sub(block(v,range(len(q)),H),mul(block(v,range(len(q)),C),s))
    assert mul(q,section)==mul(section,k)
    assert not any(map(any,mul(k,k)))
    return k


def test():
    # Two diagonal pairs c0 -> b0, c1 -> b1, and H=(x,y,z).
    # Levels count steps of size four. The two nonzero indirect
    # entries have path lengths two and three respectively.
    q = [[0]*7 for _ in range(7)]
    levels = (2,1,2,1,3,1,0)
    for i,j,value in [(2,0,1),(3,1,1),(2,4,3),(3,0,5),(5,0,7),(6,1,11)]:
        q[i][j] = value
        assert 0 <= levels[j]-levels[i] <= 1
    B = [[F(1,1+i+j) for j in range(7)] for i in range(7)]
    J = mul(B,q)
    K = [[0,0,0],[-21,0,0],[165,0,0]]
    for rows in (ident(7),ident(7)[::-1],B):
        assert reduce_flux(mul(rows,B),mul(rows,J),[0,1],[2,3],[4,5,6])==K
    print("flux change, chain section, square and drops 2,3 PASS",K[1][0],K[2][0])


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test()
