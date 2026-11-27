import unittest
from fractions import Fraction as F
from itertools import product
from connected_third import solve,kernel_coefficients_zero,multidegree_quotient
from common_zero_second import summary,priors,zero,IDENTITY,head

def joint_bruteforce():
    sites=[zero]
    for _ in range(3):sites.append(head(sites[-1],3))
    t=[summary((x,3))[-1] for x in sites[:-1]]
    Z=[F(0)]*8;N=[F(0)]*8
    for ((a,p),(b,q),(c,r),(d,s)) in product(*(priors(x).items() for x in sites)):
        x,y,z=t[0][a,b][0],t[1][b,c][0],t[2][c,d][0]
        w=p*q*r*s
        h=[w,w*x,w*y,w*x*y,w*z,w*x*z,w*y*z,w*x*y*z]
        Z=[i+j for i,j in zip(Z,h)]
        if a==IDENTITY:N=[i+j for i,j in zip(N,h)]
    return N,Z

class Tests(unittest.TestCase):
    def test_repeated_marks(self):
        z0=kernel_coefficients_zero(F(3,5),2)
        self.assertEqual(z0,(1,F(6,5),F(11,50),F(-39,125)))
        Z={(k,0):a for k,a in enumerate(z0)}
        # N=(1+3y)Z, after quotient all mixed terms must be zero.
        N={**Z,**{(k,1):3*a for k,a in enumerate(z0)}}
        q=multidegree_quotient(N,Z,(3,1))
        self.assertEqual(q[0,1],3)
        self.assertEqual(q[3,1],0)

    def test_three_real_edges(self):
        r=solve()
        N,Z=joint_bruteforce()
        self.assertEqual(r['N'],list(map(str,N)))
        self.assertEqual(r['Z'],list(map(str,Z)))
        # Direct degree-three coefficient with (1+u)^(-1)=1-u+u^2-u^3.
        a,b,c=Z[1],Z[2],Z[4]
        d,e,f=Z[3],Z[5],Z[6]
        exact=N[7]-N[6]*a-N[5]*b-N[3]*c+N[4]*(2*a*b-d)+N[2]*(2*a*c-e)+N[1]*(2*b*c-f)+N[0]*(-Z[7]+2*(a*f+b*e+c*d)-6*a*b*c)
        self.assertEqual(F(r['third_distinct']),exact)
        self.assertNotEqual(F(r['without_raw_triple']),exact)
        self.assertTrue(exact)
if __name__=='__main__': unittest.main()
