"""Re-export exact K from the pinned cache only; certify.py is forced onto its read-only branch."""
import argparse,hashlib,sys
from pathlib import Path
a=argparse.ArgumentParser()
a.add_argument('--candidate-dir',type=Path,required=True); a.add_argument('--native-dir',type=Path,required=True)
a=a.parse_args()
pins={'certify.py':'a195673c20d341ca132306850234c5b159830b329c9d336fac883d801bde6ae3',
'proposal.py':'d52e78092e95fea81a9529383982f988ac0a7e6b29a7eee62114b13302a2f6b6',
'test_transport_rank.py':'c370f3ab0f4322aad068025445ede59b6c740e540506506d5a4c0325d458295e',
'native_cofactor_bridge.py':'810ea66d0417a7a13eeebec902f079bc5e243b3f0f2880e267db6d681acccfc7',
'chosen_solution.npy':'defbb01306241ef64c9f463d58f5c10c9d379554b609024ad31b41d3840633dc'}
pinsn={'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}
for directory, pp in ((a.candidate_dir,pins),(a.native_dir,pinsn)):
    for k,h in pp.items():assert hashlib.sha256((directory/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(a.candidate_dir))
sys.argv=['certify.py',str(a.native_dir),str(a.candidate_dir/'chosen_solution.npy')]
assert len(sys.argv)==3
s=(a.candidate_dir/'certify.py').read_text()
key='out=dict(q_pin='
assert s.count(key)==1
s=s.replace(key,'out=dict(exact_K=[[[str(z.re),str(z.im)] for z in row] for row in K],exact_K_error=str(epsilon),q_pin=')
exec(compile(s,str(a.candidate_dir/'certify.py'),'exec'),dict(__name__='__main__'))

