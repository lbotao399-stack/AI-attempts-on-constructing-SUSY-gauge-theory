import unittest,random
from site_frame_dp import solve,axial_signature,AX,zero,R,apow,outside_mean_score,J,pw
from two_tag_incident import path,mul,inv
from itertools import product

def direct_frame(center,root,target,order):
    start=tuple(a+b for a,b in zip(center,root))
    def steps(dst):
        return [(i,1 if dst[i]>=root[i] else -1) for i in order for _ in range(abs(dst[i]-root[i]))]
    # path uses periodic global positive coordinates.
    start=tuple(a%48 for a in start)
    return mul(inv(path(start,steps(zero))),path(start,steps(target)))

class Tests(unittest.TestCase):
    def test_dp(self):
        r=solve()
        self.assertEqual(r['states'],[16]*3)
        self.assertEqual(r['raw_mass'],[82051224]*3)
        self.assertEqual(r['compressed_triples'],4096)
        self.assertEqual(r['outside_difference'],'-146072/2657205')
    def test_path_replay(self):
        rng=random.Random(22)
        for center in (zero,(0,3,0,0),(0,0,3,0),(0,0,0,3)):
            u=tuple(-c for c in center)
            roots=[zero,(0,-1,0,0),(0,1,0,0),(0,4,-3,-3)]
            roots += [tuple(rng.randint(-R,R) for i in range(4)) for j in range(120)]
            for root in roots:
                for target in [zero,(0,1,1,0),(0,1,0,1),(0,-4,4,4)]:
                    order=rng.sample(range(4),4)
                    before=order[:order.index(1)]
                    match=all(root[i]==u[i] for i in set(AX)-set(before))
                    k=axial_signature(before,int(root[1]>u[1]),match,u,target)
                    self.assertEqual(apow(k),direct_frame(center,root,target,order))
if __name__=='__main__':unittest.main()
