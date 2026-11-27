import unittest
from fractions import Fraction as F
from common_zero_score import solve
from two_site_outside_cut import solve as cut
class Tests(unittest.TestCase):
    def test_global_jet(self):
        r=solve()
        self.assertEqual(r['base'],'59157/79507')
        self.assertEqual(r['derivative'],'530543335147550623161368/2343787760459876276195325')
        self.assertEqual(len(r['edges']),8)
        axis3=next(e for e in r['edges'] if e[0]==[0,0,0,0] and e[1]==3)
        self.assertEqual(axis3[-1],cut()['posterior_012'][1])
        self.assertEqual(sum(F(e[-1]) for e in r['edges']),F(r['derivative']))
if __name__=='__main__':unittest.main()
