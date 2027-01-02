"""Tiny matrices for finite symbolic examples. Integers or fractions unless noted."""
from itertools import permutations


def ident(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def mul(a,*args):
    for b in args:
        bt = tr(b)
        a = [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]
    return a


def scale(a,c):
    return [[c*v for v in row] for row in a]


def add(*args):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*args)]


def block(a,b,c,d):
    return [x+y for x,y in list(zip(a,b))+list(zip(c,d))]


def kron(a,b):
    return [[u*v for u in row for v in col] for row in a for col in b]


def parity(seq):
    return (-1)**sum(u>v for i,u in enumerate(seq) for v in seq[i+1:])


def det(a):
    from math import prod
    return sum(parity(p)*prod(a[i][j] for i,j in enumerate(p)) for p in permutations(range(len(a))))


def sub(a,rows,cols):
    return [[a[i][j] for j in cols] for i in rows]


def pf(a):
    if not a:
        return 1
    if len(a)%2:
        return 0
    def term(j):
        ix = [i for i in range(1,len(a)) if i!=j]
        return (-1)**(j+1)*a[0][j]*pf(sub(a,ix,ix))
    return sum(term(j) for j in range(1,len(a)) if a[0][j])
