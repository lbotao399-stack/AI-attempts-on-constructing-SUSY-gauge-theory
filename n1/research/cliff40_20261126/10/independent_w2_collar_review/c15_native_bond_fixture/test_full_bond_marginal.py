import unittest
from fractions import Fraction as F
from full_bond_marginal import solve

class Test(unittest.TestCase):
    def test_conditional_marginal(self):
        r=solve()
        self.assertEqual(r['positive_two_bond_labels'],43046721)
        self.assertEqual(r['compressed_group_pairs'],9)
        self.assertEqual(r['Z'][0],'1')
        self.assertTrue(all(sum(F(row[2]) for row in g)==1 for g in r['groups']))
        self.assertEqual(r['mixed'],'37779024825514671635648/18898664525988019399376804925')
        self.assertNotEqual(r['mixed'],'1067589632/6340140625')
if __name__=='__main__':unittest.main()
