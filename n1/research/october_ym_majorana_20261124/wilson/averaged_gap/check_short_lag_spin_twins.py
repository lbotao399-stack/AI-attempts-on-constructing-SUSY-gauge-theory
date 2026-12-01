"""Folded spin spectra at the Wilson endpoint, using exact transfer ratios."""
from fractions import Fraction as F
from math import comb


def solve(matrix, vector):
    rows = [list(row)+[y] for row, y in zip(matrix, vector)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                pivot = rows[j][i]
                rows[j] = [a-pivot*b for a, b in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def check(n, nodes):
    k = len(nodes)-1
    r = F(2592,2593)
    t = n//3
    def folded(q, u):
        return (r*q)**u-(r*q)**(n-u)
    weights = [F(1)]+solve([[folded(q,u) for q in nodes[1:]] for u in range(k)],
                            [-folded(nodes[0],u) for u in range(k)])
    def diff(u):
        return sum(w*folded(q,u) for q,w in zip(nodes,weights))
    assert all(diff(u) == 0 for u in range(k))
    assert diff(t-1) != diff(t+1)
    def planes(s, u):
        return [sum(((r*q)**u*(abs(w)+s*v*w)+(r*q)**(n-u)*(abs(w)-s*v*w))
                    for q,w in zip(nodes,weights)) for v in (1,-1)]
    def num(s):
        def centered(a,b):
            return (b-a)/2
        p = [sum(planes(sign,t-1))-sum(planes(sign,t+1)) for sign in (s,-s)]
        deriv = [centered(*(planes(sign,u)[0]-planes(sign,u)[1] for u in (t-1,t+1)))
                 for sign in (s,-s)]
        return (-p[0]*deriv[1]+p[1]*deriv[0])/2
    for u in range(k):
        assert planes(1,u) == planes(-1,u)
    for u in range(n+1):
        assert sum(planes(1,u)) == sum(planes(-1,u))
    assert num(1) == -num(-1) != 0


def check_both_signs(n):
    r, t = F(2592,2593), n//3
    nodes = [F(1),F(1,2),F(1,4)]
    def folded(q, u):
        return q**u-r**(n-2*u)*q**(n-u)
    weights = [F(1)]+solve([[folded(q,u) for q in nodes[1:]] for u in range(2)],
                            [-folded(nodes[0],u) for u in range(2)])
    def rows(spin, choice, u):
        full, electric, electric_squared = (F(0) for _ in range(3))
        for w,q in zip(weights,nodes):
            for tau,thermal in ((spin,q**u),(-spin,r**(n-2*u)*q**(n-u))):
                pol = 2 if tau*choice*w > 0 else -1
                full += thermal*abs(w)
                electric += thermal*abs(w)*pol
                electric_squared += thermal*abs(w)*pol**2
                if tau == 1 and q == 1:
                    full += thermal
                    electric -= 2*thermal
                    electric_squared += 4*thermal
        return full, electric, electric_squared
    for spin in (1,-1):
        for u in range(2):
            assert rows(spin,1,u) == rows(spin,-1,u)
    for choice in (1,-1):
        p = [rows(i,choice,t)[0] for i in (1,-1)]
        slopes = [[(rows(i,choice,t-1)[j]/r-r*rows(i,choice,t+1)[j])/2 for j in (0,1)]
                  for i in (1,-1)]
        (dp,ep),(dm,em) = slopes
        assert -choice*(dp*em-dm*ep) > 0
        assert -choice*(p[0]*em+p[1]*ep) > 0


if __name__ == '__main__':
    for nodes in ([F(1), F(1,2), F(0)], [F(1), F(3,4), F(1,4), F(0)]):
        k = len(nodes)-1
        for u in range(32):
            direct = sum(F((-1)**j, k*(2 if j in (0,k) else 1))*q**u
                         for j,q in enumerate(nodes))
            aliases = sum(F(2*comb(2*u,u-j),4**u) for j in range(k,u+1,2*k))
            assert direct == aliases
    check(45, [F(1),F(3,4),F(1,2)])
    check(63, [F(1),F(7,8),F(5,8),F(1,2)])
    check(90, [F(1),F(15,16),F(3,4),F(9,16),F(1,2)])
    for n in (48,60,90,120,180,360,720):
        check_both_signs(n)
    print('Both centered fitting products reverse in seven exact folded examples.')
    print('Three exact folded spectra match all tested short-time Grams and reverse the physical-time numerator.')
