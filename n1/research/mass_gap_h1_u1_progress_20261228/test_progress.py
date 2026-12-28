#!/usr/bin/env python3
"""Regression checks for the two independent diagnostic ledgers."""
import copy,json,runpy,unittest
from pathlib import Path
HERE=Path(__file__).resolve().parent
M=runpy.run_path(str(HERE/'verify.py')); assess=M['assess']
def load(n):return json.loads((HERE/n).read_text())

class Progress(unittest.TestCase):
    def setUp(self):self.r=load('rubric.json');self.i=load('initial.json');self.official={'evidence':{},'completion':None}
    def calc(self,r=None,i=None,rev=None,official=None):return assess(r or self.r,i or self.i,rev or [],self.official if official is None else official,check_evidence=False)
    def test_baselines(self):
        x=self.calc();self.assertEqual(x['systems']['H1']['graded_exact'],'135/2');self.assertEqual(x['systems']['H1']['closed_atomic_weight'],20);self.assertEqual(x['systems']['U1']['graded_exact'],'185/4');self.assertEqual(x['systems']['U1']['closed_atomic_weight'],0);self.assertFalse(x['systems']['H1']['terminal_complete']);self.assertFalse(x['systems']['U1']['terminal_complete'])
    def test_false_commit_even_if_worktree_blob_matches(self):
        e=copy.deepcopy(self.i['systems']['H1']['A1']['evidence'][0]);e['commit']='0'*40
        with self.assertRaises(ValueError):M['evidence']([e])
    def test_weight_mutation(self):
        r=copy.deepcopy(self.r);r['systems']['H1'][0]['weight']+=1
        with self.assertRaises(ValueError):self.calc(r=r)
    def test_missing_dependency(self):
        r=copy.deepcopy(self.r);r['systems']['H1'][0]['dependencies']=['unknown']
        with self.assertRaises(ValueError):self.calc(r=r)
    def test_cycle(self):
        r=copy.deepcopy(self.r);r['systems']['H1'][0]['dependencies']=['H1.E4']
        with self.assertRaises(ValueError):self.calc(r=r)
    def test_h1_cannot_preclose(self):
        i=copy.deepcopy(self.i);i['systems']['H1']['E4']['grade']='1'
        with self.assertRaises(ValueError):self.calc(i=i)
        for x in i['systems']['H1'].values():x['grade']='1'
        with self.assertRaises(ValueError):self.calc(i=i)
        self.assertTrue(self.calc(i=i,official={'evidence':{'H1':['test-review','test-theorem']},'completion':None})['systems']['H1']['terminal_complete'])
    def test_u1_cannot_preclose(self):
        i=copy.deepcopy(self.i)
        for x in i['systems']['U1'].values():x['grade']='1'
        with self.assertRaises(ValueError):self.calc(i=i)
        for x in i['systems']['H1'].values():x['grade']='1'
        with self.assertRaises(ValueError):self.calc(i=i,official={'evidence':{'H1':['test-review','test-theorem']},'completion':None})
    def test_wrong_grade(self):
        i=copy.deepcopy(self.i);i['systems']['H1']['D1']['grade']='0.99'
        with self.assertRaises(ValueError):self.calc(i=i)
    def test_stale_transition_and_reuse_review(self):
        s=copy.deepcopy(self.i['systems']['H1']['D1']);s['grade']='1';s['remaining']='';rr={'id':'test-review','date':'2026-12-28','author':'a','reviewer':'b','scope':'test','receipt':'test'}
        d={'atom':'H1.D1','previous':'1/2','new':s,'review':rr}
        with self.assertRaises(ValueError):self.calc(rev=[d])
        d['previous']='3/4';x=self.calc(rev=[d]);self.assertEqual(x['systems']['H1']['graded_exact'],'275/4');self.assertEqual(x['systems']['U1']['graded_exact'],'185/4')
        t=copy.deepcopy(d);t['atom']='H1.D5';t['previous']='3/4'
        with self.assertRaises(ValueError):self.calc(rev=[d,t])
    def test_self_review(self):
        s=copy.deepcopy(self.i['systems']['H1']['D1']);s['grade']='1';s['remaining']='';d={'atom':'H1.D1','previous':'3/4','new':s,'review':{'id':'test','date':'2026-12-28','author':'a','reviewer':'a','scope':'test','receipt':'test'}}
        with self.assertRaises(ValueError):self.calc(rev=[d])

if __name__=='__main__':unittest.main()
