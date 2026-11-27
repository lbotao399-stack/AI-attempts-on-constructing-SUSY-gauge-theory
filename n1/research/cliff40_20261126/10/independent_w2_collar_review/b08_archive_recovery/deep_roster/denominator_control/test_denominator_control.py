import copy,json,unittest
from fractions import Fraction as Q
import denominator_control as d
M=["-7/8","-13/16","-3/4"]
P=d.sha(b"synthetic fixture, not physical evidence")
def lookup(vals,err="0",slope="0",tail="0"):
 law={"roster_schema":"bounded-ward-explicit-v1","masses":M,
      "mass_roster_sha256":d.sha(json.dumps(M,separators=(",",":")).encode()),
      "side":6,"beta":"8","source_sites":[0,21,111,126],"haar_probability":"1/64","pure_sweeps":256,"fraction":"1/2"}
 sig=d.sha(json.dumps(law,sort_keys=True,separators=(",",":")).encode())
 raw=json.dumps({"law":law,"law_sha256":sig,
   "mass_results":[{"mass":m,"strata":{"balanced":{"raw_D":v}}} for m,v in zip(M,vals)]}).encode()
 spec={"schema":d.SCHEMA,"analyzer_report_sha256":d.sha(raw),"law_sha256":sig,"units":d.RAW,
  "stratum":"balanced","target_scope":"window_estimator","nodes":[{"mass":m,"absolute_error":err,"proof_sha256":P} for m in M],
  "edges":[{"left":a,"right":b,"absolute_slope":slope,"derivative_proof_sha256":P,
            "tail_status":"bounded","tail_absolute":tail,"tail_proof_sha256":P} for a,b in zip(M,M[1:])]}
 return raw,spec
class T(unittest.TestCase):
 def test_negative_uniform(self):
  o=d.run(*lookup(["-1","-1","-1"],slope="2",tail="1/128"))
  self.assertEqual(o["conditioned_uniform_sign"],-1)
  self.assertEqual(o["edges"][0]["target_D_interval"],(-Q(137,128),-Q(119,128)))
 def test_positive_uniform(self):
  o=d.run(*lookup(["1","1","1"],slope="2"))
  self.assertEqual(o["conditioned_uniform_sign"],1)
 def test_negative_nodes_do_not_cover_between(self):
  o=d.run(*lookup(["-1","-1","-1"],slope="32"))
  self.assertIsNone(o["conditioned_uniform_sign"]);self.assertEqual(o["edges"][0]["target_D_interval"][1],0)
 def test_unresolved_tail(self):
  b,s=lookup(["-1","-1","-1"])
  s["edges"][0].update(tail_status="unresolved",tail_absolute=None,tail_proof_sha256=None)
  o=d.run(b,s);self.assertIsNone(o["conditioned_uniform_sign"]);self.assertEqual(o["edges"][0]["state"],"unresolved_tail")
  s["edges"][0]["tail_absolute"]="0"
  with self.assertRaisesRegex(ValueError,"unresolved tail"):d.run(b,s)
 def test_bounded_tail_can_block(self):
  o=d.run(*lookup(["-1","-1","-1"],slope="2",tail="1"))
  self.assertIsNone(o["conditioned_uniform_sign"])
 def test_drift_conditional_only(self):
  b,s=lookup(["-1","-1","-1"])
  s["target_scope"]="target_signed_law_conditional"
  o=d.run(b,s)
  self.assertIn("No stationary confidence",o["scope"])
 def test_global_inconsistency(self):
  b,s=lookup(["1","0","-1"])
  s["nodes"][1]["absolute_error"]="1"
  o=d.run(b,s)
  self.assertEqual({e["state"] for e in o["edges"]},{"inconsistent_envelope"})
 def test_cross_binding(self):
  b,s=lookup(["-1","-1","-1"])
  for key,val in [("law_sha256","0"*64),("analyzer_report_sha256","0"*64),("units","normalized_D")]:
   bad=copy.deepcopy(s);bad[key]=val
   with self.assertRaises(ValueError):d.run(b,bad)
 def test_invalid_assertion_and_shape(self):
  b,s=lookup(["-1","-1","-1"])
  for key,val in [("absolute_slope","-1"),("absolute_slope",0),("derivative_proof_sha256",""),("left","1"),("tail_absolute","1.0")]:
   bad=copy.deepcopy(s);bad["edges"][0][key]=val
   with self.assertRaises(ValueError):d.run(b,bad)
 def test_missing_edge_and_legacy_data(self):
  b,s=lookup(["-1","-1","-1"])
  s["edges"].pop()
  with self.assertRaisesRegex(ValueError,"edges must cover"):d.run(b,s)
  with self.assertRaises(KeyError):d.run(b"{}",s)
if __name__=="__main__":unittest.main(verbosity=2)

