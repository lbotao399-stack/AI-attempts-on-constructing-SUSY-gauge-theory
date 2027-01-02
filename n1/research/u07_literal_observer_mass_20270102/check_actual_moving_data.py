#!/usr/bin/env python3
"""Exact source-signature and exponent checks, not a new Lean replay."""
from fractions import Fraction as F
import hashlib
import re
import subprocess

BASE='45ce40323324dbb3897467e97e394b13cbe824d3'
ROOT='n1/research/overlap_adjoint_20261205/MovingObserver/'
PINS={
'MovingActual.lean':'34e00d3cd557e10f001b311df3b9c0927a1a66d4',
'MovingData.lean':'c56eeed262d89d2a916ed1f3f511a876478c6581',
'MovingTheorem.lean':'a40225c4fc92d3a64fe97b76644cc33c41dee6c6',
'MovingProbability.lean':'ec2a6b973a48f44a5550786e0c5feb138a9a42db',
'MovingPaths.lean':'148c81408d9f498ee96e19e89f67eef1b7c211f4',
'FORMAL_REVIEW.md':'caa4815f9c2f85cc4936e294c09038d42499bcec',
'BOREL_REVIEW.md':'3aaa65b8dbacea7caa12d1f45afcf848ed4bcace',
'history.md':'c26dbc421d62d55680b444919292767dfb3888b2',
'angle.md':'3a56b9356cd11e1d5cac94a2577b4ffa50fd912a',
'concentration.md':'abc90d7e76b96a7aad4162833109a6eb2e48e321',
    'tilt.md':'41c95fb57c71ef04db01ec7f7464f1463e13109c'}
def get(name):
    b=subprocess.check_output(['git','show',f'{BASE}:{ROOT}{name}'])
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==PINS[name]
    return b.decode()
D={n:get(n) for n in PINS}
fields=re.findall(r'^  (\w+)\s*:',D['MovingData.lean'].split('structure Data where')[1].split('\ntheorem actual_deficit')[0],flags=re.M)
expected='path_nonneg rows columns H strong I S cover boxes F k count χ fix ν small C C0 ball K K0 overlap J commute children card z E E0 δ₀ gradient cost A A0 δ direct load threshold'.split()
assert fields==expected,(fields,expected)
assert 'Measure.map links ν = linkMeasure s.reference.geometry.n' in D['MovingActual.lean']
assert 'M < totalMark links Z s.mass (h^2) r ω' in D['MovingActual.lean']
assert '48 * (s.reference.geometry.n:ℝ)^4 * h^2 * r * P / M' in D['MovingTheorem.lean']
# Exact exponent in the full-mark (not just hot-trace) native budget.
h2=F(2)-F(1,256); r=F(2)+F(1,64); M=F(1,256)
assert -4+h2+r-M==F(1,128)
assert h2-2==-F(1,256)
assert -4+h2+r==F(3,256)
# Strict margins for localization, direct variance and root counts for 128 alphas.
for i in range(1,129):
    alpha=F(i,128); chi=alpha/64; gamma=chi/32
    assert 8*gamma-chi <= -chi/2
    assert gamma < F(1,8)
    assert -F(1,8) <= -8*chi
    eta=-6*chi+4*gamma
    assert eta == 2*chi+4*gamma-alpha/8
    exponents=[eta,2*gamma-chi,2*gamma+eta,4*gamma-chi]
    assert max(exponents)==-7*chi/8 < -chi/2
    assert 2*chi < 1
# Exact charge of a fixed edge: monotone paths through the positive base.
for R in [3,9,27,81]:
    box=2*R+1
    for k in range(box-1):
        exact=2*(k+1)*(box-k-1)*box**3
        assert exact<=box**5
        # Literal row count and weighted path cost use each prescribed edge once.
        assert F(exact*2*4*box,R**4) <= 8*F(box**6,R**4)
print(f'PASS {len(PINS)} exact original blobs; {len(fields)} native Data fields; 128 localization/variance exponents; full-mark exponent 1/128.')
