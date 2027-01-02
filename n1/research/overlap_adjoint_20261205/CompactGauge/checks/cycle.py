"""Full oriented pair, polynomial Wick constraint and strict two-distance margin."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from channels import gamma, chir, c, planes
from matrix import add, mul, scale, tr, block, det, sub, pf, ident
from rank import exterior2


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def adj(a):
    indices = [tuple(j for j in range(len(a)) if j!=k) for k in range(len(a))]
    return [[(-1)**(i+j)*det(sub(a,s,r)) for j,s in enumerate(indices)]
            for i,r in enumerate(indices)]


def defect(a,b,c1,d):
    t = mul(a,adj(b),c1,adj(d))
    return det(t)**2*trace(t)**3-trace(adj(t))**3


def clifford():
    # Upper triangle in the six ordered spin pairs.
    coeff = [mul(c,scale(add(ident(4),scale(chir,s)),Q(1,2))) for s in (1,-1)]
    coeff += [mul(c,g,chir) for g in gamma]
    u = [[a[i][j] for i,j in planes] for a in coeff]
    for v in list(ident(4))+list(product([-1,1], repeat=4)):
        r2 = sum(t*t for t in v)
        spin = mul(add(*(scale(g,t) for g,t in zip(gamma,v))),c)
        gap = mul(u,scale(exterior2(spin),-1),tr(u))
        expect = block([[0,r2],[r2,0]],[[0]*4]*2,[[0,0]]*4,
                       [[4*y*x-2*r2*(i==j) for j,y in enumerate(v)] for i,x in enumerate(v)])
        assert gap == expect
        for i,j in product(range(6),repeat=2):
            total = 0
            for (x,y),(h,k) in product(planes, repeat=2):
                # Pair indices 1,2 at the first point, 3,4 at the second.
                m = block([[0]*2]*2,sub(spin,(x,y),(h,k)),
                          scale(tr(sub(spin,(x,y),(h,k))),-1),[[0]*2]*2)
                total += coeff[i][x][y]*coeff[j][h][k]*pf(m)
            assert total == gap[i][j]


def cycle():
    def vertex(n,t):
        return [[(4+t)*(i==j)+((i+t)*(j+2)+3*i)%7-3 for j in range(n)] for i in range(n)]
    maps = [vertex(6,t) for t in range(4,8)]
    lines = [vertex(4,t) for t in range(4,8)]
    assert all(det(a) for a in maps+lines)
    for case in range(4):
        z = [[row[:] for row in a] for a in maps]
        g = [[row[:] for row in a] for a in lines]
        if case==1:
            z[1][0] = z[1][1]
        if case==2:
            g[3][2] = g[3][3]
        if case==3:
            g[0][1] = g[0][3]
        pairs = [scale(mul(z[i],exterior2(line),tr(z[j])),-8*m)
                 for (i,j),line,m in zip([(0,1),(2,1),(2,3),(0,3)],g,[2,3,2,3])]
        assert defect(*pairs)==0

    v = [[1-2*(i==j) for j in range(4)] for i in range(4)]
    def target(t):
        return block([[0,t],[t,0]],[[0]*4]*2,[[0]*2]*4,v)
    a,b = target(Q(1,4)),target(Q(1))
    t = mul(a,scale(adj(b),1/det(b)),a,scale(adj(b),1/det(b)))
    assert t == [[(Q(1,16) if i<2 else 1)*(i==j) for j in range(6)] for i in range(6)]
    assert trace(t)**3-det(t)*(trace(adj(t))/det(t))**3 == Q(-57375,512)
    assert defect(a,b,a,b)!=0
    error = 6*Q(1,128)
    ratio = 2*error/(1-error)
    assert ratio == Q(6,61) and (1+ratio)**2-1 == Q(768,3721)<Q(1,4)
    assert (Q(1,16)+Q(1,4))*Q(5,4)==Q(25,64)<Q(3,4)**2
    # Independent scale adjustments by vertex cannot produce this cycle.
    assert defect(b,b,b,b)==0


def fourth():
    # Integer numerator after multiplying each edge by 27.
    h = mul(gamma[3],c)
    coords = [0,1,2,3,0,1,2,3]
    result = []
    for d in [1,3,6,8]:
        total = 0
        for colors in product(range(d),repeat=4):
            def entry(i,j):
                r,s = i//2,j//2
                if r==s or colors[r]!=colors[s]:
                    return 0
                return 27*h[coords[i]][coords[j]]//((r-s)**3)
            a = [[entry(i,j) for j in range(8)] for i in range(8)]
            total += pf(a)
        full = Q(total,27**4)
        disconnected = d*d*(1+Q(1,729))
        assert full-disconnected==Q(2*d,27)
        result.append((d,str(full),str(disconnected)))
    assert result[-1]==(8,'47152/729','46720/729')
    return result


if __name__=='__main__':
    clifford()
    cycle()
    print('720 oriented pairs, Wick matrices including singular edges, 1/128 margin and fourth cumulants',fourth())
