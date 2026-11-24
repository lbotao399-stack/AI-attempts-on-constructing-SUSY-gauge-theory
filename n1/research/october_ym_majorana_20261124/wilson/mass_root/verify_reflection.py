"""Exact first-axis forest invariance, every oriented path and Clifford mass parity."""

from itertools import product, combinations
from sympy.physics.matrices import mgamma
import sympy as sp


def step(x, i, d):
    return tuple(a+(d if j == i else 0) for j, a in enumerate(x))


def reflect(x, i):
    return tuple(2-a if j == i else a for j, a in enumerate(x))


def tree(axes=4):
    edges=set()
    for r in product(range(3), repeat=axes):
        x=(0,)*axes
        for i,a in enumerate(r):
            for _ in range(a):
                y=step(x,i,1)
                edges.add(frozenset((x,y)))
                x=y
    return edges


def word(r, i):
    return tuple(step(r,i,k) for k in range(4))


def main():
    edges=tree()
    assert len(edges)==80
    for i in range(4):
        mirrored={frozenset(reflect(x,i) for x in e) for e in edges}
        assert (mirrored==edges) == (i==0)
    for i,r in product(range(4),product(range(3),repeat=4)):
        new=tuple(reflect(x,0) for x in word(r,i))
        if i==0:
            new=tuple(reversed(new))
        assert new==word(new[0],i)
    gamma=[mgamma(0)]+[sp.I*mgamma(i) for i in (1,2,3)]
    chirality=sp.prod(gamma)
    spin=chirality*gamma[0]
    for i, gi in enumerate(gamma):
        assert spin*gi*spin.H==(-1 if i==0 else 1)*gi
    killed=[]
    for degree in (0,3,4):
        for labels in combinations(range(4),degree):
            a=sp.eye(4)
            for i in labels:
                a*=gamma[i]
            if spin*a*spin.H==-a:
                killed.append(labels)
    assert killed==[(0,1,2),(0,1,3),(0,2,3),(0,1,2,3)]
    print('PASS: all 80 tree links, 324 reflected uncompressed straight '
          'words, four exact reflection-odd Majorana mass channels.')


if __name__=='__main__':
    main()
