import unittest
from fractions import Fraction as F
from two_link_mixed import solve,raw_mixed

class Tests(unittest.TestCase):
    def test_actual_four_labels(self):
        r=solve()
        self.assertEqual(len(r['rows']),4)
        self.assertEqual(len({tuple(row[:2]) for row in r['rows']}),4)
        self.assertEqual(r['exact_mixed'],'1067589632/6340140625')
        self.assertEqual(r['exact_mixed'],r['independent_check'])
        self.assertEqual(r['naive_unweighted_slope_product'],'-533794816/6340140625')
        self.assertNotEqual(r['exact_mixed'],r['naive_unweighted_slope_product'])
        N,Z=(list(map(F,r[key])) for key in ('N_xor','Z'))
        self.assertNotEqual(F(r['exact_mixed']),N[3]/Z[0])
    def test_axis_guard(self):
        with self.assertRaisesRegex(ValueError,'bare beta'): solve('Wilson.beta')
    def test_zero_total(self):
        with self.assertRaisesRegex(ValueError,'zero total'): raw_mixed([1]*4,[0,1,1,1])

if __name__=='__main__': unittest.main()
