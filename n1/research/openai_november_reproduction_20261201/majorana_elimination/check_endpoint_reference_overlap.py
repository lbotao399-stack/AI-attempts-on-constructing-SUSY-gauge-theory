"""Finite controls for the active stencil and conditional Hellinger separation."""
from fractions import Fraction as F
from itertools import product


def neighbor(x, axis, sign):
    return tuple(i+sign*(k==axis) for k,i in enumerate(x))


def check_mask():
    origin = (0,0,0,0)
    sites = [origin]+[neighbor(origin,k,sign) for k,sign in product(range(4),(-1,1))]
    faces = []
    for k, side in product((1,2,3),(-1,1)):
        corners = {origin,neighbor(origin,0,1),neighbor(origin,k,side),
                   neighbor(neighbor(origin,0,1),k,side)}
        faces.append(frozenset(corners))
        for site in sites:
            assert min(sum(abs(i-j) for i,j in zip(site,p,strict=True)) for p in corners)<=1
    assert len(set(faces))==6
    d = F(1,2592)
    for face_count in (6,20,400,30000):
        sine_squared = d*d/(96*10**6*face_count)
        assert 6*4*10**6*face_count*sine_squared==d*d/4
        assert 6*sine_squared < 1  # 1-cos h <= sin²h for this angle.


def check_marginal_odds():
    # The two conditional laws have distinct allowed odds and different mixtures
    # over the remote field. Events 0/1 are the two distinguished central cells.
    left = ((F(1,10),F(2,10)),(F(1,5),F(1,2)))
    right = ((F(1,5),F(1,10)),(F(1,10),F(1,20)))
    def mix(rows,w):
        return [w*rows[0][i]+(1-w)*rows[1][i] for i in range(2)]
    for i,j in product(range(11),repeat=2):
        p,q = mix(left,F(i,10)),mix(right,F(j,10))
        assert p[1]*q[0] >= 4*p[0]*q[1]
        assert p[1]>=2*q[1] or q[0]>=2*p[0]
        assert min(*p,*q)>=F(1,20)
    for k in range(1,11):
        good_affinity = F(9,10)**k
        bad = F(1,100)**k
        assert bad+(1-bad)*good_affinity < 1


def check_bridge():
    # On an integer grid in half-step units take exp(X/(2J)) = 1,2,3.
    values = (1,2,3)
    mass = (F(1,7),F(2,7),F(4,7))
    def partition(k):
        return sum(w*v**k for w,v in zip(mass,values,strict=True))
    for steps in range(1,17):
        forward, reverse, second = F(1), F(1), F(1)
        for i in range(steps):
            left,mid,right = (partition(2*i+j) for j in range(3))
            forward *= mid/left
            reverse *= mid/right
            second *= right*left/mid**2
        assert forward/reverse == partition(2*steps)/partition(0)
        assert second == partition(2*steps)/partition(0)/forward**2
        assert second == partition(0)/partition(2*steps)/reverse**2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_mask()
    check_marginal_odds()
    check_bridge()
    print('Six common plaquettes at nine mask sites; 121 conditional-odds mixtures and 16 partition bridges passed.')
