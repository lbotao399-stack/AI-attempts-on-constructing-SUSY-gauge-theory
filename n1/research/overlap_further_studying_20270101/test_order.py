"""Exact monomial check of the transverse obstruction of order.md, section 3."""
from itertools import combinations


def axis_factor(word,axis):
    return all(a[1-axis]==0 and a[axis]>0 for a in word)


def survivors(degree):
    # For each monomial tensor projected on the positive powers, a transverse
    # coefficient is a coordinate row. At order zero these rows first kill all
    # positive triples. At order one only triples with a constant can remain.
    mons = [(i,j) for i in range(degree+1) for j in range(degree+1-i)]
    axes = [(1,0),(0,1)]
    positive,constant,out = 0,0,[]
    for w in combinations(mons,3):
        if sum(i+j for i,j in w)!=degree:
            continue
        if w[0]!=(0,0):
            positive += 1
            assert any(not axis_factor(w,d) for d in (0,1))
            continue
        constant += 1
        for d,mon in enumerate(axes):
            if mon not in w and not axis_factor(w[1:],d):
                break
        else:
            out.append(w)
    return positive,constant,out


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert survivors(2)[-1]==[((0,0),(0,1),(1,0))]
    a,b,z = survivors(10)
    assert not z and a and b
    print("degree ten, positive triples, triples with constant, survivors",a,b,len(z))
