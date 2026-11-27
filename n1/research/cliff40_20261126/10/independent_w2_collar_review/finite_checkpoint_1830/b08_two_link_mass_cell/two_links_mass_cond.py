"""Exact native fixed-field mass interval, and finite disk integration arithmetic."""
import sys,json,re
from pathlib import Path
from fractions import Fraction as Q
from math import factorial,comb
from hashlib import sha256
from itertools import product
from raw_ward_estimator import add,sub,mul,div,gap,wedge
sys.set_int_max_str_digits(30000)
DATA=Path(__file__).with_name('two_links_field.json')
PIN='faa2d3b342ca9e3221b0d488ba58aa653f7b4dce9f13911d0801565561e2c814'
def outer(a):
 n=10**16
 return [str(Q((a[0]*n).__floor__(),n)),str(Q((a[1]*n).__ceil__(),n))]
def mass_cell():
 d=DATA.read_bytes();assert sha256(d).hexdigest()==PIN
 j=json.loads(d);P=Q(j['positive_Pf_ratio'])
 # Exact native compact support and Frobenius bilinear constant per mark.
 # Each basis matrix norm is 2, within each source/sink slab distinct
 # matrices are Hilbert-Schmidt orthogonal, and /4 is literal 4-origin average.
 from two_links_native_field import geometry,coords
 links={(tuple((t,0,0,0)),1):tuple(map(Q,v)) for t,v in (
  (0,('3/5',0,0,'4/5')),(1,('3/5','16/25',0,'12/25')))}
 f=geometry(links)
 f={key:tuple(Q(str(x)) for x in vals) for key,vals in f.items()}
 def sq(test):return sum(sum(z*z for z in v) for (x,pl),v in f.items() if test(x,pl))
 o=coords[0]; assert all(sq(lambda x,p:x==coords[i])==0 for i in (21,111,126))
 aa=sq(lambda x,p:x==o)
 bs=(sq(lambda x,p:x[0]==2),sq(lambda x,p:x[0] in (1,3) and p[0]==0)/4,
     sq(lambda x,p:x[0] in (1,3))/4)
 from math import isqrt
 def up(x):
  g=10**6;t=isqrt((x.numerator*g*g)//x.denominator)
  return Q(t if t*t*x.denominator==x.numerator*g*g else t+1,g)
 C=tuple(up(aa*b) for b in bs for i in range(2))
 # 1-cos(pi/6)-eta > 13/100 using sqrt(3)<1.733.
 g=Q(13,100); eta=Q(1,41472)
 assert Q(1)-Q(1733,2000)-eta>g
 z={}
 hp=None
 for h in (eta,)+tuple(Q(1,10**k) for k in range(1,15)):
  if h>eta:continue
  ee=[v*h/g**2 for v in C]
  a=[Q(x)/P for x in j['stats']['full']['raw_over_Pf_free']]
  marks={k:(v-ee,v+ee) for k,v,ee in zip(('chi0','chi1','T0','T1','S0','S1'),a,ee)}
  D,B=wedge(marks)
  if min(D[0],B[0])>0 and all(gap(x)>0 for x in marks.values()):
   hp=h;z=dict(m_range=[str(-h),'0'],g_lower=str(g),Lipschitz_per_mark=list(map(str,(v/g**2 for v in C))),
    D_box=[float(v) for v in D], B_box=[float(v) for v in B], D_outward_rational=outer(D),B_outward_rational=outer(B),native_means_no_Pf_scale=True)
   break
 assert hp is not None
 return z
def disk(i,j):
 if i%2 or j%2:return Q()
 a,b=i//2,j//2
 return Q(factorial(2*a)*factorial(2*b),4**(a+b)*factorial(a)*factorial(b)*factorial(a+b+1))
def checked(p,degree):
 assert isinstance(p,dict) and p and all(type(i) is type(j) is int and i>=0 and j>=0 and i+j<=degree for i,j in p)
 return {ij:Q(c) for ij,c in p.items()}
def integral(p,degree=14,K=160):
 # Exponent h(w,z)=8[(5+3/5)w+(4/5)z]=224/5 w+32/5 z. |h|<46 on disk.
 h0,h1=Q(224,5),Q(32,5);L=46;assert h0*h0+h1*h1<L*L
 p=checked(p,degree)
 # Parity permits ~1/4 terms; no exponential of floats.
 ans=Q()
 hp=[h0**k/factorial(k) for k in range(K+1)]
 zp=[h1**k/factorial(k) for k in range(K+1)]
 from functools import lru_cache
 mm=lru_cache(None)(disk)
 for (i,j),c in p.items():
  if c:
   ans+=c*sum((hp[a]*zp[b]*mm(i+a,j+b) for a in range(i%2,K+1,2) for b in range(j%2,K+1-a,2)),Q())
 tail=Q(L**(K+1),factorial(K+1))/(1-Q(L,K+2))*sum(map(abs,p.values()))
 # Common e^-48 omitted; positive cancels from projections and D ratios.
 return ans-tail,ans+tail
def conditional(m,custody,expected_digest=None):
 # Missing authentic polynomial rows must not be substituted from a point, symmetry,
 # or from previous all-identity centered conditional.
 needed={'manifest','vacuum','chi0','chi1','T0','T1'}
 no={'status':'UNKNOWN_MISSING_ACTUAL_BIVARIATE_SOURCE_COEFFICIENTS'}
 if type(custody) is not bytes or not isinstance(expected_digest,str) or sha256(custody).hexdigest()!=expected_digest:
  return no
 def unique(pairs):
  d=dict(pairs)
  if len(d)!=len(pairs):raise ValueError('duplicate polynomial term')
  return d
 rows=json.loads(custody,object_pairs_hook=unique)
 if not isinstance(rows,dict) or set(rows)!=needed or rows['manifest']!='PINNED_ORIGINAL_TWO_LINK_RESPONSE_FOR_FIXED_MASS:'+m:
  return no
 def decode(x):
  if type(x) is not dict or not x:raise ValueError('missing exact support')
  out={}
  for k,v in x.items():
   if not re.fullmatch(r'(0|[1-9][0-9]*),(0|[1-9][0-9]*)',k) or type(v) not in (int,str):raise ValueError('wrong support/rational')
   out[tuple(map(int,k.split(',')))]=Q(v)
  return out
 custody={k:decode(rows[k]) for k in needed-{'manifest'}}
 Z=integral(custody['vacuum'],12)
 if Z[0]<=0:return {'status':'UNKNOWN_POSITIVE_DENSITY'}
 H={k:integral(custody[k]) for k in ('chi0','chi1','T0','T1')}
 D=sub(mul(H['chi0'],H['T1']),mul(H['chi1'],H['T0']))
 return {'status':'ARITHMETIC_ONLY_ASSUMES_AUTHENTIC_PINNED_COEFFICIENTS','conditional_D':div(D,mul(Z,Z))}
def main():
 assert disk(0,0)==1 and disk(2,0)==Q(1,4) and disk(2,2)==Q(1,24)
 assert conditional('0',None)['status'].startswith('UNKNOWN')
 assert conditional('0',b'{}','0'*64)['status'].startswith('UNKNOWN')
 k=integral({(0,0):1},0);j=integral({(0,0):2},0)
 assert j==(2*k[0],2*k[1]) and k[0]>0
 print(json.dumps(dict(actual_fixed_two_link_mass_cell=mass_cell(),
   absent_actual_conditional=conditional('0',None),disk_positive_control=[float(x) for x in k],
   vacuum_polynomial_degree=12,cofactor_mark_polynomial_degree=14,
   integration_scope='one fixed-rest coupling, not full original gauge law'),indent=2))
if __name__=='__main__':main()
