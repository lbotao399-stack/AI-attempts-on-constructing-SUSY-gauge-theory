import unittest
from fractions import Fraction as F
from itertools import product
from common_zero_second import solve,summary,pair,priors,zero,IDENTITY,head
from common_zero_score import solve as first

class Tests(unittest.TestCase):
    def test_three_actual_site_bruteforce(self):
        # Induced live 2-edge path, all other factors held at zero.
        y=head(zero,3); z=head(y,3)
        e,f=(zero,3),(y,3)
        X,Y=summary(e),summary(f)
        n=[F(0)]*3; h=[F(0)]*3
        for (a,pa),(b,pb),(c,pc) in product(priors(zero).items(),priors(y).items(),priors(z).items()):
            x,x2=X[-1][a,b]; y1,y2=Y[-1][b,c]
            w=pa*pb*pc
            r=[w,w*(x+y1),w*(x2+y2+2*x*y1)]
            h=[i+j for i,j in zip(h,r)]
            if a==IDENTITY:n=[i+j for i,j in zip(n,r)]
        self.assertEqual(h[0],1)
        direct=n[2]-2*n[1]*h[1]-n[0]*h[2]+2*n[0]*h[1]**2
        local=X[2]-2*X[0]*X[1]
        bridge=2*pair(e,f)
        self.assertNotEqual(bridge,0)
        self.assertEqual(direct,local+bridge)
    def test_common_ambient(self):
        a=solve()
        self.assertEqual(a['first'],first()['derivative'])
        self.assertEqual((a['edges_radius_2'],a['distinct_incident_pairs'],a['external_pairs']),(64,28,56))
        self.assertEqual(a['second'],'-149048689218427115226047795639495122758340384/373099749164730411455099955329680477864726125')
        self.assertNotEqual(F(a['second']),F(a['same_edge'])+F(a['pairs_both_incident']))
if __name__=='__main__':unittest.main()
