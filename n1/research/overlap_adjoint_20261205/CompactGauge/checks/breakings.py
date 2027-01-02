"""Exact inversion of the local contact rule, including cubic and crossed hits."""
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import blade, gamma, c, chir, planes
from matrix import ident, kron, mul, scale, tr


def hits():
    patterns = [(),(0,),(1,),(0,0),(0,1),(1,1),
                (0,0,0),(0,0,1),(0,1,1),(1,1,1)]
    trials=0
    # One for mixed, zero for field. Cross edges consume a slot at each breaking.
    for s,t,cross in product(patterns,patterns,range(4)):
        if len(s)+cross>3 or len(t)+cross>3:
            continue
        a=[(0,i) for i in s]+[(1,i) for i in t]+[(2,0)]*cross
        n=len(a)
        def f(mask):
            raw=[a[i] for i in range(n) if mask>>i&1]
            if (2,0) in raw:
                return 0
            return int(all([v for u,v in raw if u==j] in ([],[1,1,1]) for j in (0,1)))
        op=[f(i) for i in range(1<<n)]
        expected=list(op)
        for i in range(n):
            for mask in range(1<<n):
                if mask>>i&1:
                    op[mask]-=op[mask^(1<<i)]
        if s==t==(1,1,1):
            assert op[-1]==0
        for m in range(1<<n):
            assert sum(v for i,v in enumerate(op) if i&m==i)==expected[m]
        trials+=1
    return trials


def double():
    j=kron(ident(2),[[0,1],[-1,0]])
    def bar(a):
        return [[u.conjugate() for u in row] for row in a]
    def pair(v,a,u):
        return mul(tr(bar(v)),a,u)[0][0]
    def charge(u):
        return mul(j,bar(u))
    assert mul(tr(j),c,j)==bar(c)
    for p in planes:
        for a in [blade(p),*gamma,chir,*(mul(blade(p),g) for g in gamma)]:
            for u in [[[1],[2j],[-3],[4j]],[[1j],[1],[1-1j],[-4]]]:
                v=mul(blade(p),u)
                z,w=pair(v,a,u),pair(v,a,charge(u))
                assert pair(charge(v),a,charge(u))==z.conjugate()
                assert pair(charge(v),a,u)==-w.conjugate()
                assert (z*pair(charge(v),a,charge(u))-w*pair(charge(v),a,u)
                        ==z*z.conjugate()+w*w.conjugate())


if __name__=='__main__':
    double()
    print(hits(), "breaking assignment patterns and the signed double-hit spin test passed.")

