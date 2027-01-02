"""Check the adjoint trace and the discriminant forms from Cartan data."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


def diagram(t, r):
    # Row i is the value of simple root i on the simple coroots.
    edges = [(i,i+1) for i in range(r-1)]
    scale = [1]*r
    if t in "DE":
        edges[-1] = (r-3 if t == 'D' else 2, r-1)
    if t == 'B':
        scale[-1] = 2
    if t == 'C':
        scale[:-1] = [2]*(r-1)
    if t == 'F':
        scale = [1,1,2,2]
    if t == 'G':
        scale = [3,1]
    a = [[2*int(i==j) for j in range(r)] for i in range(r)]
    for i,j in edges:
        a[i][j] = -max(1,scale[j]//scale[i])
        a[j][i] = -max(1,scale[i]//scale[j])
    return a,scale


def data(t, r):
    # dimension, dual Coxeter number, nontrivial central generators
    if t == 'A':
        return r*(r+2), r+1, [(r+1,Q(r,r+1))]
    if t == 'B':
        return r*(2*r+1), 2*r-1, [(2,Q(1))]
    if t == 'C':
        return r*(2*r+1), r+1, [(2,Q(r,2))]
    if t == 'D':
        return r*(2*r-1), 2*r-2, [(4,Q(r,4))] if r%2 else [(2,Q(r,4))]*2
    return {'E6':(78,12,[(3,Q(4,3))]), 'E7':(133,18,[(2,Q(3,2))]),
            'E8':(248,30,[]), 'F4':(52,9,[]), 'G2':(14,4,[])}[t+str(r)]


def invert(a):
    r = len(a)
    b = [list(map(Q,row))+[Q(i==j) for j in range(r)] for i,row in enumerate(a)]
    det = 1
    for i,row in enumerate(b):
        pivot = row[i]
        det *= pivot
        b[i] = [v/pivot for v in row]
        for j in range(r):
            if j != i:
                b[j] = [x-b[j][i]*y for x,y in zip(b[j],b[i])]
    return det, [tuple(v[r:]) for v in b]


def roots(a):
    r = len(a)
    queue = [tuple(int(i==j) for j in range(r)) for i in range(r)]
    seen = set(queue)
    for v in queue:
        h = tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*a))
        yield v,h
        for i,x in enumerate(h):
            z = v[:i]+(v[i]-x,)+v[i+1:]
            if z not in seen:
                queue.append(z)
                seen.add(z)


def test_type(t,r):
    a,s = diagram(t,r)
    dim,dual,gens = data(t,r)
    rs = list(roots(a))
    assert len(rs)+r == dim
    highest=max(rs,key=lambda pair:sum(pair[0]))[1]
    assert min(highest)>=0
    assert sum(v!=0 for v in highest)==(2 if t=='A' and r>1 else 1)
    for i in range(r):
        for j in range(r):
            assert s[i]*a[i][j] == s[j]*a[j][i]
            assert sum(h[i]*h[j] for _,h in rs) == 2*dual*s[i]*a[i][j]
    det,inv = invert(a)
    cols = list(zip(*inv))
    # In the coweight basis the Gram matrix is A^{-T} diag(s).
    norms = [inv[i][i]*s[i] for i in range(r)]
    idx = []
    residues = {tuple([Q(0)]*r)}
    for order,norm in gens:
        i = next(k for k,w in enumerate(cols)
                 if k not in idx and norm == norms[k] and (t != "D" or k >= r-2)
                 and lcm(*(x.denominator for x in w)) == order)
        idx.append(i)
        residues = {tuple((x+k*y)%1 for x,y in zip(old,cols[i]))
                    for old in residues for k in range(order)}
    assert det == len(residues)
    if t=='D' and r%2==0:
        assert inv[idx[0]][idx[1]] == Q(r-2,4)
    for i,j in product(idx,repeat=2):
        assert (dual*s[j]*inv[j][i]).denominator == 1
    if t in 'ADE' and det > 1:
        perm = list(range(r))
        if t == 'A':
            perm.reverse()
        if t == 'D':
            perm[-2:] = perm[-2:][::-1]
        if (t,r)==('E',6):
            perm[:-1] = perm[:-1][::-1]
        if (t,r)==('D',4):
            perm[0],perm[2],perm[3] = 2,3,0
        assert all(a[i][j]==a[perm[i]][perm[j]] for i,j in product(range(r), repeat=2))
        def pairing(v,w):
            return sum(v[i]*s[i]*a[i][j]*w[j] for i,j in product(range(r),repeat=2))%1
        fixed = {v for v in residues if tuple(v[i] for i in perm)==v}
        for v in residues:
            moved = tuple(v[i] for i in perm)
            assert moved in residues
            assert all(pairing(v,w)==pairing(moved,w) for w in fixed)
        if (t,r)==('D',4):
            assert len(fixed)==1
    return len(rs)


def check():
    families = [(t,r) for t,m in zip('ABCD',(1,2,2,4)) for r in range(m,17)]
    families += [('E',r) for r in (6,7,8)] + [('F',4), ('G',2)]
    total = sum(test_type(*key) for key in families)
    for n in range(2,101):
        for k in range(1,n+1):
            if n%k==0:
                assert (Q(n-1,n)*(n//k)**2).denominator == k//gcd(k,n//k)
    orbital=-4*(Q(4,24)-Q(1,4))
    majorana=2*(Q(8,24)-Q(2,4)-Q(4,4)+1+Q(2,4))
    assert orbital-4==Q(-11,3) and majorana==Q(2,3)
    assert orbital-4+majorana==-3
    assert [3*data(t,r)[1] for t,r in families[-5:]]==[36,54,90,27,12]
    counts = [0]*6
    for a,b,c,d,e,f in product(range(3),repeat=6):
        pf = a*f-b*e+c*d
        residue = (-6*Q(2,3)*pf)%6
        assert residue == 2*(pf%3)
        counts[int(residue)] += 1
    assert counts == [261,0,234,0,234,0]
    print('root systems',len(families),'roots',total,'SU(3) residues',counts)


if __name__=='__main__':
    check()
