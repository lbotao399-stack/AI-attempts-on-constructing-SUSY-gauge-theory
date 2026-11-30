"""Exact optimal time-sheet coefficients and transfer-filter contraction checks."""

from fractions import Fraction as F
from math import prod

from replay_threshold_filter import coefficients, filtered


def main():
    a = F(2593,2592)
    h = (a-1/a)/2
    kappa = (a*a+2*a-1)/(4*a*a*h)
    dm = (F(1,2)+kappa/a)/(2*h)
    # Each bound is the floor of the exact optimal coefficient norm.
    cases = [((0,1,2,3),17414253505,17414249354),
             ((0,2,7,10),434601418,434601314),
             ((0,3,8,11),316134702,316134626),
             ((0,3,9,12),241445292,241445234),
             ((0,3,10,14),155095143,155095106),
             ((-1,0,2,3),6531605260,6531603704),
             ((-4,-1,6,10),155334624,155334587),
             ((-5,-1,7,11),101977705,101977681),
             ((-5,-1,8,12),85298268,85298248),
             ((-6,-1,9,14),52192472,52192459)]
    for sheets,plus,minus in cases:
        for sign,lower in ((1,plus),(-1,minus)):
            q = coefficients(sign,sheets)
            cubic = (F(1,2) if sign==1 else F(1,10))-dm-kappa+2*kappa*kappa
            target = [0,-1,-2*kappa,-6*(cubic+kappa-F(1,3))]
            assert all(sum(v*j**r/a**j for j,v in q.items())==t/(2*h)
                       for r,t in enumerate(target))
            norm = sum(map(abs,q.values()))
            assert lower<=norm<lower+1
            for t in range(sheets[0],sheets[-1]+1):
                # Scaled cubic dual polynomial at every allowed time.
                value = sum((1 if v>0 else -1)*a**(j-t)*prod(F(t-i,j-i) for i in sheets if i!=j)
                            for j,v in q.items())
                assert abs(value)==1 if t in sheets else abs(value)<1
            if sheets==(0,1,2,3):
                # Independent exact spectral atom, evaluated without Taylor truncation.
                z = F(2,3)
                y = 1-a*z
                direct = (y+(F(1,2)-kappa)*y**2+cubic*y**3)/(2*h)
                assert sum(v*z**j for j,v in q.items())==direct
                planes = {}
                for t in range(15):
                    for x,v in (("E",2),("B",3)):
                        for other,w in (("E",2),("B",3)):
                            entry = z**t*v*w
                            planes[t,sign,x,other] = entry,entry
                small,large = (2,3) if sign==1 else (3,2)
                for u in (5,6):
                    r,g = filtered(planes,u,sign,sheets)
                    assert r[0]==r[1]==z**u*(small-direct*large)**2
                    assert g[0]==g[1]==z**u*large**2
    for sign in (1,-1):
        q = coefficients(sign,(0,1944,3888,5832))
        assert 17 < (1+sum(map(abs,q.values())))**2 < 18
    print("Twenty exact moment and sharp dual certificates, both one-atom stencils and both long-stride bounds passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
