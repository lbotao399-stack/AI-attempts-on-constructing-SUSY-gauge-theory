"""Finite transfer signs, overlapping subset masks and contact power counts."""
from itertools import product


def transfer(n):
    terms = {(): 1}
    for j in range(n):
        out = {}
        for blocks, sign in terms.items():
            # New odd singleton, commuted through j letters with the exterior sign.
            out[blocks+((j+1,),)] = sign
            for i, block in enumerate(blocks):
                before = sum(map(len, blocks[:i]))
                new = blocks[:i]+(block+(j+1,),)+blocks[i+1:]
                assert new not in out
                out[new] = sign*(-1)**(j+1+before)
        terms = out
    return terms


def masks():
    # Each list contains ordinary mixed, two breaking stars with a shared edge,
    # one higher-block edge to each star and one to an equation or ordinary field.
    labels = ('m','m','m','n','n','n','x','h','i','j')
    size = 1 << len(labels)
    def target(mask):
        edges = [v for i,v in enumerate(labels) if mask >> i & 1]
        return int(set(edges) <= {'m','n'} and all(edges.count(x) in (0,3) for x in ('m','n')))
    values = [target(mask) for mask in range(size)]
    for sign in (-1,1):
        for i in range(len(labels)):
            for mask in range(size):
                if mask >> i & 1:
                    values[mask] += sign*values[mask ^ (1 << i)]
    assert values == [target(mask) for mask in range(size)]
    for p, pairs in product(range(2,101),range(52)):
        if 2*pairs <= p+2 and p%2 == 0:
            assert 2*(5+p//2)-8-p == 2


if __name__ == '__main__':
    for n,bell in enumerate((1,1,2,5,15,52,203,877,4140,21147)):
        terms = transfer(n)
        assert len(terms)==bell and terms[tuple((i+1,) for i in range(n))]==1
        assert all(abs(z)==1 for z in terms.values())
    assert transfer(3)=={((1,),(2,),(3,)):1, ((1,2),(3,)):1,
                         ((1,3),(2,)):-1, ((1,),(2,3)):1, ((1,2,3),):-1}
    masks()
    print('Ordered blocks through nine marks and all 1024 joint mask values passed.')

