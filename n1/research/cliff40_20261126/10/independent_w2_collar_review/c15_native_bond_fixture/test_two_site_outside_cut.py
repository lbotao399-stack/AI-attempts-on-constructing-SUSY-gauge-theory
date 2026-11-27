import unittest
from fractions import Fraction as F
from two_site_outside_cut import solve
class Tests(unittest.TestCase):
    def test_exact_cut(self):
        r=solve()
        self.assertEqual((r['pairs'],len(r['cut'])),(256,14))
        self.assertEqual(r['z012'][0],'1')
        base,d1,d2=map(F,r['posterior_012'])
        self.assertEqual(base,F(59157,79507))
        self.assertEqual(d1,F(2669409806103083800456,36058273237844250403005))
        self.assertNotEqual(d1,0) # replacing a held-out edge by a constant would erase this
        self.assertLess(d2,0)
if __name__=='__main__':unittest.main()
