import copy,json,unittest
from pathlib import Path
from fractions import Fraction as Q
from raw_ward_estimator import *
L=dict(source=CONVENTION,beta=8,mass='-1/100000',envelope_id='frozen_defensive_common')
SIG=Path('/tmp/susy-e07-d4.9yRFVkr3/sampled_d4_protocol/beta8_signed_ward_transfer/receipt.json')
BASE=(3,1,1,2,1,2)
def make_decks(entries,box=False):
 return {d:{k:([v,v] if box else v) for k,v in zip(MARKS,entries)} for d in DECKS}
def row(i,p,e,v):
 return {'id':str(i),'law':L.copy(),'envelope':e,'oriented_pf':p,
         'origins':{str(o):make_decks(v) for o in ORIGINS}}
def payload():
 return dict(kind='native_raw_cofactors',law=L.copy(),
  rows=[row(0,2,1,BASE),row(1,-1,2,(1,0,1,0,0,0)),row(2,0,1,(1,0,0,0,0,0))])
def joint():
 return dict(kind='external_joint_interval',law=L.copy(),certificate_id='synthetic-test-only',
   plus=dict(law=L.copy(),vacuum=[2,3],raw=make_decks(BASE,True)),
   minus=dict(law=L.copy(),vacuum=[0,1],raw=make_decks([0]*6,True)),reported_signed_vacuum=[1,3])
class Tests(unittest.TestCase):
 def test_empirical_correct_weight_and_zero_pf(self):
  out=reduce_rows(payload());d=out['decks']['full']
  self.assertEqual(out['signed_vacuum'],(Q(1,2),)*2)
  self.assertEqual(d['signed_means']['chi0'],(Q(3),)*2)
  self.assertEqual(d['signed_means']['T0'],(Q(1),)*2)
  self.assertEqual(d['ratio'],(Q(2,15),)*2)
 def test_no_perfield_ratio(self):
  p=payload();p['rows'][0]['ratio']=1
  with self.assertRaises(ValueError):reduce_rows(p)
 def test_no_unweighted_fallback(self):
  p=payload();p['rows'][0]['envelope']=0
  with self.assertRaises(ValueError):reduce_rows(p)
  p['kind']='unweighted_raw_cofactors'
  with self.assertRaises(ValueError):reduce_rows(p)
 def test_wrong_origin_or_duplicate(self):
  p=payload();p['rows'][0]['origins'].pop('126')
  with self.assertRaises(ValueError):reduce_rows(p)
  p=payload();p['rows'][1]['id']='0'
  with self.assertRaises(ValueError):reduce_rows(p)
 def test_normalization_unknown_while_raw_ratio_exists(self):
  p=payload();p['rows'][0]['oriented_pf']='1/2'
  out=reduce_rows(p);self.assertEqual(out['signed_vacuum'],(0,0))
  self.assertGreater(gap(out['decks']['full']['raw_D']),0)
  self.assertIsNone(out['decks']['full']['ratio'])
 def test_law_mismatch(self):
  p=payload();p['rows'][0]['law']['mass']='-1/90000'
  with self.assertRaises(ValueError):reduce_rows(p)
 def test_joint_interval_consistency(self):
  p=joint();r=audited_joint_box(p)
  self.assertEqual(r['signed']['signed_vacuum'],(1,3))
  self.assertEqual(r['abs_vacuum'],(2,4))
  self.assertEqual(r['signed']['decks']['full']['ratio'],(0,0))
  p['reported_signed_vacuum']=[2,4]
  with self.assertRaises(ValueError):audited_joint_box(p)
 def test_z_zero_in_box(self):
  p=joint();p['minus']['vacuum']=[0,3];p['reported_signed_vacuum']=[-1,3]
  self.assertIsNone(audited_joint_box(p)['signed']['decks']['full']['ratio'])
 def test_D_inside_error_gate(self):
  A={d:{k:[v,v] for k,v in zip(MARKS,(0,0,1,1,1,3))} for d in DECKS}
  out=transfer(A,Q('1e-10'))['magnetic']
  self.assertIsNone(out['ratio_signed']);self.assertIsNone(out['ratio_sign_transfer_error'])
 def test_sign_bound_certificate_identity(self):
  p=dict(kind='native_abs_mark_boxes',law=dict(L,envelope_id='original_beta8_wilson_abs_native_pf'),
      certificate_id='synthetic-boxes',abs_normalized=make_decks(BASE,True))
  r=beta8_transfer(p,SIG.read_bytes())['decks']['full']
  e=r['wedge_error'];self.assertLess(e,Q('2e-473'))
  self.assertEqual(r['D_signed'],(5-e,5+e))
  self.assertLess(r['ratio_sign_transfer_error'],Q('4e-474'))
  p['law']['beta']=4
  with self.assertRaises(ValueError):beta8_transfer(p,SIG.read_bytes())
  with self.assertRaises(ValueError):beta8_transfer(p,b'SHA-looking-string-not-proof')
if __name__=='__main__':unittest.main(verbosity=2)
