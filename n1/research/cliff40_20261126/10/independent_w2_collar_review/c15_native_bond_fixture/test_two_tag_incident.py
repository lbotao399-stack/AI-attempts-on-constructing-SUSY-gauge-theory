import unittest
from fractions import Fraction as F
import mpmath as m
from two_tag_incident import evaluate

class Test(unittest.TestCase):
    def test_exact_weight_and_derivative(self):
        out=evaluate('incoming_Rep.beta','0')
        self.assertEqual(out['bond_masses'],['130321/43046721','109744/43046721'])
        self.assertEqual(out['posterior_marked_derivative'],'23104/79625')
    def test_independent_prob_quotient(self):
        out=evaluate('incoming_Rep.beta','1/17')
        with m.workdps(59):
            # The common normalizer cancels analytically, but unequal
            # intrinsic weights and the moving tag posterior do not.
            r0,r1=m.mpf(63)/65,m.mpf(5)/13
            p=lambda b:1/(1+m.mpf(16)/19*m.exp(-2*b*(r0-r1)))
            self.assertLess(abs(m.diff(p,m.mpf(1)/17)-m.mpf(out['posterior_marked_derivative'])),m.mpf('1e-55'))
    def test_units(self):
        with self.assertRaisesRegex(ValueError,'bare beta'): evaluate('Wilson.beta','1/17')

if __name__=='__main__':unittest.main()
