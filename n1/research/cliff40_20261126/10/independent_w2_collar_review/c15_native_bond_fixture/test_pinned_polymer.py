"""Exact rational deletion checks with heterogeneous and delta site priors."""
import unittest
from itertools import product,combinations
from fractions import Fraction as F
from controlled_positive_beta import EPS,B,disk_coefficients

GRAPH=((0,1),(1,2),(0,2),(2,3)) # site 4 is isolated
PRIORS={0:{0:F(1)},1:{0:F(1,3),1:F(2,3)},2:{0:F(3,5),1:F(2,5)},
        3:{1:F(1)},4:{0:F(2,7),1:F(5,7)}}

def f(e,x,y):return EPS*((e[0]+2*e[1]+x+2*y)%3-1)
def graph(S):return [e for e in GRAPH if set(e)<=S]
def p(S,edges,priors,as_activity=False):
    out=F(0)
    from math import prod
    S=sorted(S)
    for z in product(*(priors[v] for v in S)):
        x=dict(zip(S,z))
        fm=[f(e,x[e[0]],x[e[1]]) for e in edges]
        out+=prod(priors[v][x[v]] for v in S)*prod((a if as_activity else 1+a) for a in fm)
    return out

def rooted_connected(E,v):
    for j in range(1,len(E)+1):
        for Q in combinations(E,j):
            V={x for e in Q for x in e}
            if v not in V:continue
            reach={v}
            while True:
                nxt=reach|{x for e in Q if set(e)&reach for x in e}
                if nxt==reach:break
                reach=nxt
            if reach==V:yield Q,V

class Tests(unittest.TestCase):
    def test_all_deletion_rows_with_pins(self):
        for k in range(1,6):
            for nodes in combinations(range(5),k):
                S=set(nodes); E=graph(S)
                for v in S:
                    Z=p(S,E,PRIORS)
                    T=S-{v}; Z0=p(T,graph(T),PRIORS)
                    rhs=sum(p(V,Q,PRIORS,True)*p(S-V,graph(S-V),PRIORS) for Q,V in rooted_connected(E,v))
                    self.assertEqual(Z,Z0+rhs)
                    self.assertLessEqual(abs(Z/Z0-1),B)
    def test_empty_edge_graph(self):
        for S in (set(),{0},{3},{4},{0,3,4}):
            self.assertEqual(p(S,graph(S),PRIORS),1)
        self.assertEqual(disk_coefficients(0),0)
    def test_pinning_retains_incident_factor(self):
        S=set(range(5))
        alt=dict(PRIORS);alt[0]={1:F(1)}
        self.assertNotEqual(p(S,graph(S),PRIORS),p(S,graph(S),alt))
        T=S-{0}
        self.assertEqual(p(T,graph(T),PRIORS),p(T,graph(T),alt))
    def test_real_radius_contains_1_17(self):
        self.assertLess(8*F(2,17),1)
if __name__=='__main__':unittest.main()
