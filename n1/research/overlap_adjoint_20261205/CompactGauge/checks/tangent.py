"""Check both charged eigenlines and the axial pole using unnormalised integer directions."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from channels import gamma, chir
from matrix import ident, mul, add, scale


def trace(a):
    return sum(a[i][i] for i in range(4))


def sandwich(a):
    return add(*(mul(g, a, g) for g in gamma))


def responses():
    count = 0
    for v in product(range(-2, 3), repeat=4):
        r2 = sum(t*t for t in v)
        if not r2:
            continue
        k = add(*(scale(g,t) for t,g in zip(v,gamma)))
        assert mul(k,k) == scale(ident(4),r2)
        for t, g in zip(v,gamma):
            # Multiply every response by 16 |v|^2, clearing unit-vector denominators.
            y = scale(add(scale(g,r2),scale(k,-2*t)),-2j)
            axial = scale(mul(g,chir),0.5j)
            kinetic = trace(mul(scale(g,2j),sandwich(y)))
            assert kinetic == 16*(-2*r2+4*t*t)
            results = []
            for b,inv in [(ident(4),ident(4)),(chir,chir),(axial,scale(axial,4))]:
                assert mul(b,inv) == ident(4)
                inner = scale(mul(k,b,k),4)
                if b==chir:
                    assert inner == scale(chir,-4*r2)
                if b==axial:
                    assert inner == scale(mul(y,chir),-1)
                results.append(kinetic+trace(mul(inv,sandwich(inner))))
            assert results == [16*(2*r2+4*t*t)]*2+[0]
            count += 3
    return count


def ends():
    left = [[i-3*j+2j*(i+j) for j in range(4)] for i in range(4)]
    right = [[i*j+1j*i for j in range(4)] for i in range(4)]
    for g in gamma:
        axial = scale(mul(g,chir),0.5j)
        def change(b):
            return scale(add(mul(b,left),mul(right,b)),-1)
        for b,inv in [(ident(4),ident(4)),(chir,chir),(axial,scale(axial,4))]:
            assert trace(mul(inv,change(b)))+trace(mul(scale(g,2j),change(scale(g,0.5j))))==0


if __name__=='__main__':
    ends()
    print(responses(), 'integer-scaled pole tests and external wave cancellations passed')
