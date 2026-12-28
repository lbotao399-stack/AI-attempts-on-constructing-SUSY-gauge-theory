"""Finite algebra checks only; no Wilson gauge average is evaluated."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import math

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
manifest = json.loads((HERE / 'shaoyang_weighted_sources.json').read_text())
for name, digest in manifest['sha256'].items():
    assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name


def shift(v, t):
    q, r = divmod(t, len(v))
    return (-1 if q % 2 else 1) * v[r]


def dc(v):
    return [(shift(v, t+1)-shift(v, t-1))/2 for t in range(len(v))]


out = {'base': manifest['base'], 'source_hashes_verified': len(manifest['sha256']),
       'scope': 'finite algebra; no interacting measure estimate', 'sizes': []}
for n in (3, 6, 12, 24, 48, 96):
    f = [F((t*t+3*t) % 17, 7) for t in range(n)]
    s = [F((t*t*t+2) % 19, 11) for t in range(n)]
    assert sum(x*y for x, y in zip(dc(f), s)) == -sum(x*y for x, y in zip(f, dc(s)))
    one = [F(1)]*n
    expected = [F(1)]+[F(0)]*(n-2)+[F(-1)]
    assert dc(one) == expected
    seam = -sum(x*y for x, y in zip(dc(one), s))
    assert seam == s[-1]-s[0] == sum(dc(s))
    # Nonzero exact counterexample to a periodic/zero seam replacement.
    linear = [F(t+1) for t in range(n)]
    witness = -sum(x*y for x, y in zip(dc(one), linear))
    assert witness == n-1 and witness != 0
    cosine = [math.cos(math.pi*t/n) for t in range(n)]
    cos_seam = -sum(float(x)*y for x, y in zip(dc(one), cosine))
    assert abs(cos_seam + 1 + math.cos(math.pi/n)) < 1e-14
    # ell=1, thermal p=pi. Central derivative's multiplier is sin(ap)/a.
    a = 1/n
    multiplier = math.sin(a*math.pi)/a
    error = abs(multiplier-math.pi)
    assert abs(multiplier) <= math.pi
    assert error <= a*a*math.pi**3/6 + 1e-14
    out['sizes'].append({'N': n, 'exact_seam_witness': str(witness),
                         'cosine_seam': cos_seam, 'multiplier_error': error})

exponents = {'smooth_high': F(4)-7+F(7,8),
             'seam_high': F(4)-6+F(7,8),
             'current_density_worst': F(4)-8+F(1,8)}
assert exponents == {'smooth_high': F(-17,8), 'seam_high': F(-9,8),
                     'current_density_worst': F(-31,8)}
out['N_exponents'] = {k: str(v) for k, v in exponents.items()}
for eps in (F(1,2), F(1,10), F(1,100)):
    plus, minus = (1+eps)/(2*eps), -(1-eps)/(2*eps)
    r = F(1,1000)
    assert plus+minus == 1
    assert abs(plus)+abs(minus) == 1/eps
    assert plus*r+minus*(-r) == r/eps
out['signed_counterexample'] = 'exact amplification 1/epsilon; abstract, not Wilson'
# Exact SU(2) clover in the actual constant-link Wilson field.
def mul(q, r):
    w,x,y,z = q
    v,a,b,c = r
    return (w*v-x*a-y*b-z*c, w*a+x*v+y*c-z*b,
            w*b-x*c+y*v+z*a, w*c+x*b-y*a+z*v)
def inv(q):
    return (q[0], -q[1], -q[2], -q[3])
u = (F(3,5),F(4,5),F(0),F(0))
v = (F(5,13),F(0),F(12,13),F(0))
paths = [(u,v,inv(u),inv(v)), (v,inv(u),inv(v),u),
         (inv(u),inv(v),u,v), (inv(v),u,v,inv(u))]
clover = [F(0)]*4
for path in paths:
    q = (F(1),F(0),F(0),F(0))
    for link in path:
        q = mul(q, link)
    qi = inv(q)
    clover = [z+(x-y)/8 for z,x,y in zip(clover,q,qi)]
assert clover[0] == clover[1] == clover[2] == 0
assert clover[3] != 0
out['actual_SU2_clover_quaternion'] = [str(x) for x in clover]
out['result'] = 'PASS'
print(json.dumps(out, indent=2))
