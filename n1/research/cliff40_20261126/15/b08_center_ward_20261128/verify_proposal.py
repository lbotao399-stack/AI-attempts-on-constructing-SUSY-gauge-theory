"""Replay the noncommuting chain inversion, omitted action, and tilted Haar moments."""
from itertools import combinations
import numpy as np
from scipy.special import ive
from temporal_proposal import draw, haar, inverse, multiply, plaquettes, solve_next, trace_face

rng=np.random.default_rng(149207)
for n in (3,4,6):
    t,x,h=[haar(rng,(n,n,n)) for _ in range(3)]
    for axis in range(3):
        y=solve_next(t,x,h,axis)
        observed=multiply(multiply(multiply(t,y),inverse(np.roll(t,-1,axis=axis))),inverse(x))
        assert np.max(abs(observed-h))<4e-15
    for beta in (0.,4*np.log(36)):
        u,omitted=draw(n,beta,rng)
        retained=sum((1-trace_face(u,0,i)[:-1]).sum() for i in range(1,4))
        full=sum((1-trace_face(u,i,j)).sum() for i,j in combinations(range(4),2))
        assert abs(full-retained-omitted)<1e-10
        assert np.max(abs((u*u).sum(axis=-1)-1))<1e-14
for beta in (0.5,4*np.log(36)):
    q=plaquettes(rng,(65536,),beta)
    exact=ive(2,beta)/ive(1,beta)
    assert abs(q[:,0].mean()-exact)<6*q[:,0].std()/np.sqrt(len(q))
print("Nine prescribed-face reconstructions, six full-action comparisons and two seeded Haar moment checks passed.")
