import unittest
from outside_adjacency import solve,groups_at_bond
class Tests(unittest.TestCase):
    def test_geometry(self):
        a=solve()
        self.assertEqual(a['active'],28242)
        self.assertEqual(a['inactive'],37294)
        self.assertEqual(a['bonds'],dict(two_active_candidates=100143,one_active_candidate=25650,constant_identity=136351))
        self.assertEqual(sum(a['bonds'].values()),4*16**4)
    def test_nonseparable(self):
        self.assertEqual(solve()['outside_actual_two_site_factor']['rank_one_determinant_first_jet'],'-18848/2657205')
if __name__=='__main__': unittest.main()
