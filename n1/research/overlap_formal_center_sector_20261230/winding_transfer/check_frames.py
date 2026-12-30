"""Exact quaternion checks for ordered frame transport on rank-two tori."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions required")

# Encode 1,i,j,k and their negatives by signed integers ±1,...,±4.
table=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
def mul(a,b):
    return table[abs(a)-1][abs(b)-1] * (1 if a*b>0 else -1)

def inv(a):
    return a if abs(a)==1 else -a

def prod(*q):
    r=1
    for a in q:
        r=mul(r,a)
    return r

def tr(k,u):
    return prod(k,u,inv(k))

def framed(g,u,h):
    return prod(g,u,inv(h))

def bit(k,j):
    return (k>>j)&1

def classes():
    result={}
    for i,j in product(range(1,16), repeat=2):
        if i!=j:
            result.setdefault(tuple(sorted((i,j,i^j))), (i,j))
    return result

def check():
    planes={p: pair for p,pair in classes().items() if 15 not in p}
    assert len(planes)==28
    cube=range(16)
    changed=0
    checks=0
    for u,v in planes.values():
        generators=[mul(2 if bit(u,j) else 1,3 if bit(v,j) else 1) for j in range(4)]
        deck=[prod(*(g for j,g in enumerate(generators) if bit(a,j))) for a in cube]
        found=False
        for c in cube:
            nonconstant=False
            for a in cube:
                q=deck[a]
                r=deck[c]
                qac=prod(*(g for j,g in enumerate(generators) for _ in range(bit(a,j)+bit(c,j))))
                assert abs(qac)==abs(mul(r,q))
                if qac!=mul(r,q):
                    nonconstant=True
                for b in cube:
                    p=deck[b]
                    # Test independent representative changes for two ends of an edge.
                    ga,gb=prod(2,inv(q)),prod(3,inv(p))
                    for edge in range(1,5):
                        f=framed(ga,edge,gb)
                        g1,g2=mul(ga,inv(r)),mul(gb,inv(r))
                        assert f==framed(g1,tr(r,edge),g2)==framed(-g1,tr(r,edge),-g2)
                        assigned=4
                        assert tr(r,framed(inv(ga),assigned,inv(gb)))==framed(inv(g1),assigned,inv(g2))
                        checks+=1
            found |= nonconstant
        assert found
        changed+=1
    # First fitting boundary frame I when signs agree and epsilon when signs differ.
    # Single tested edge joins two boundary vertices of opposite signs.
    candidates=[(1,1,1,1),(1,-1,1,2)]
    def assign_inner(boundary):
        accepted=next(t for t in candidates if mul(t[0],boundary)==t[1])
        return prod(inv(accepted[2]), accepted[3])
    assert assign_inner(1)==1 and assign_inner(-1)==2
    assert tr(assign_inner(1),3)==3 and tr(assign_inner(-1),3)==-3
    print('rank-two classes',len(planes),'with nonconstant direct sign',changed,
          'exact covariant frame checks',checks,'adjoint witness OK')

if __name__=='__main__':
    check()
