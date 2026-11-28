from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys
A=Path('e07_kl_wide_x_directed_cofactor.json')
B=Path('e07_kl_wide_x_actual_chart_gate.json')
assert sha256(A.read_bytes()).hexdigest()=='dc124ba3310579bf223d804dd1c9bd687692c3441f0c65e5e7b0bdd9866c946e'
a,b=[json.loads(p.read_text())for p in (A,B)]
def f(z):
 s,m,e,_=z;return (-1)**s*F(m)*F(2)**e
lo,hi=map(f,a['even']);assert hi<0
M=F(b['Rsecond_bound']);assert M<F('1.1')
# Exact common paired half-sum of opposite physical r signs, no per-arm ratio.
num=abs(sum(F(x['moment1'])for x in b['certs'])/2)
bound=num+F('1.2e-7')
h=F('3e-11')
pad=bound*h+M*h*h/2
assert pad<F('3.601e-18') and hi+pad<F('-4.185e-18')
print('baseline strict |m| <=',float(h),'margin',float(-hi-pad))
def load(p):
 return list(map(f,json.loads(Path(p).read_text())['even']))
if '--secant' in sys.argv:
 C=Path('e07_kl_wide_x_directed_cofactor_mp.json');D=Path('e07_kl_wide_x_directed_cofactor_mm.json')
 d,c=load(C),load(D)
 h=F('1e-9')
 # Interval interpolation is local on each [0,+h], [-h,0]; sup remainder Mh²/8.
 top=max(hi,c[1],d[1])+M*h*h/8
 assert top<F('-7e-18')
 print('directed secant |m| <=',float(h),'margin',float(-top), 'edges',*[float(y[1])for y in (d,c)])
