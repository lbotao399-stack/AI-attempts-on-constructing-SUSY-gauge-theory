from pathlib import Path
import json
from fractions import Fraction as Q
from math import factorial
N=25; i=N
for p in (0,1,2):
 u=Q(2*i*factorial(i)*64**(i-p),factorial(i-p)*4**i*factorial(i)*factorial(i+1))
 q=Q(16, (i+1-p)*(i+2))
 assert u/(1-q)<Q('1e-18')
def div(x,y):assert y[0]>0;return min(a/b for a in x for b in y),max(a/b for a in x for b in y)
def mul(x,y):return min(a*b for a in x for b in y),max(a*b for a in x for b in y)
def sub(x,y):return x[0]-y[1],x[1]-y[0]
def pad(x):
 e=max(abs(t) for t in x)*Q('1e-16')
 return x[0]-e,x[1]+e
def dec(x):
 s=10**12
 a=x[0]*s;b=x[1]*s
 lo=a.numerator//a.denominator;hi=-((-b.numerator)//b.denominator)
 def txt(x):return ('-' if x<0 else '')+str(abs(x)//s)+'.'+str(abs(x)%s).zfill(12)
 return [txt(lo),txt(hi)]
r=[]
for n in (48,120):
 raw=[json.loads(v,parse_float=Q) for v in Path(f'near_replayed_{n}.txt').read_text().splitlines()]
 w=pad(raw[0]['jets'][0])
 for s in raw:
  A,Y,B,K,W,C=map(pad,s['jets'])
  assert Y[0]<0<Y[1] and W[0]<0<W[1]
  ska=div(K,A);ss=div(B,A)
  kss=sub(div(C,A),mul(ss,ska))
  r.append(dict(atoms=n,row=s['row_l'],col=s['col_l'],value_rel_00=dec(div(A,w)),
         log_s2=dec(tuple(2*x for x in ss)),log_k=dec(ska),log_s2k=dec(tuple(2*x for x in kss))))
print(json.dumps(dict(coeffs=r,source_reflection_exact_odd_jet_zero=True,no_Haar_derivative_claim=True),indent=2))
