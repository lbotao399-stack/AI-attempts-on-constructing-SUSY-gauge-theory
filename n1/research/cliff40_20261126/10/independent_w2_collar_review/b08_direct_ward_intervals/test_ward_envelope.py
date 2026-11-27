import copy,unittest
from ward_envelope import evaluate,endpoints,PROTOCOL
def fixture(m,k):
    rows={"chi":[[1,1],[0,0]],"tau":[[0,0],[1,1]],"s":[[k,k],[0,0]]}
    return {"protocol":copy.deepcopy(PROTOCOL),"mass":m,
            "estimator":"direct_target_abs_clipped_bounds",
            "probes":{key:copy.deepcopy(rows) for key in ("electric","magnetic","full")}}
class Test(unittest.TestCase):
 def test_opposite_B_is_not_full_ward_bracket(self):
    f,g=fixture("-1/41472",1),fixture("0",-1)
    a=endpoints(f,g,"magnetic")
    self.assertTrue(a["opposite_numerator_endpoint_signs_from_supplied_bounds"])
    self.assertIsNone(a["ward_ratio_bracket"])
    self.assertEqual(evaluate(f)["full"]["D_sign"],1)
 def test_zero_denominator_guard(self):
    f=fixture("0",1);f["probes"]["magnetic"]["chi"][0]=[-1,1]
    self.assertIsNone(evaluate(f)["magnetic"]["ratio"])
 def test_archive_is_not_interval_input(self):
    f=fixture("0",1);f["estimator"]="old_archive_snis"
    with self.assertRaises(ValueError):evaluate(f)
 def test_base_outside_cap(self):
    with self.assertRaises(ValueError):evaluate(fixture("-1/5184",1))
 def test_wrong_clip_rejected(self):
    f=fixture("0",1);f["protocol"]["clip_cap"]=1
    with self.assertRaises(ValueError):evaluate(f)

 def test_sign_weighted_scale_does_not_claim_normalized(self):
    a=fixture("0",1); a["estimator"]="direct_target_absolute_law_sign_weighted_clipped_bounds"
    b=evaluate(a)
    self.assertIn("divide",b["scale"])
    self.assertEqual(b["full"]["B_sign"],-1)
    with self.assertRaises(ValueError):endpoints(fixture("-1/41472",1),a,"full")
 def test_protocol_changed(self):
    f=fixture("0",1);f["protocol"]["origins"]=[0]
    with self.assertRaises(ValueError):evaluate(f)
 def test_float_and_reversed_endpoints_rejected(self):
    f=fixture(0.0,1)
    with self.assertRaises(ValueError):evaluate(f)
    with self.assertRaises(ValueError):endpoints(fixture("0",1),fixture("-1/41472",-1),"full")
if __name__=="__main__":unittest.main(verbosity=2)
