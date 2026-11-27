from fractions import Fraction as Q
from native48_rational_gram_api import plus,times,neg,div,rational
from native48_pilot import R
from pathlib import Path
import hashlib,json
def b(v):
 l,h=map(rational,v)
 if l>h:raise ValueError('bad interval')
 return l,h
def sum_b(v):
 x=(Q(),Q())
 for y in v:x=plus(x,y)
 return x
KEYS=('M','Mk','Q','Qk')
MODE='full_signed_sum_then_square'
def mark_digest(markmap):
 serial=sorted((list(e),str(v)) for e,v in markmap.items())
 return hashlib.sha256(json.dumps(serial,separators=(',',':')).encode()).hexdigest()
def evaluate(rows,verified_route):
 # verified_route is external trust input; a self-reported digest is no attestation.
 bykey={r['bin']:r for r in rows}
 if len(bykey)!=len(rows) or set(bykey)!=set(verified_route['bins']):raise ValueError('bins not exhaustive')
 forms={}
 for name,r in bykey.items():
  if any(r.get(a)!=verified_route[a] for a in ('law','k','probe','mark_digest','base_measure','denominator_chain')):
   raise ValueError('mixed law or denominators')
  if r.get('mode')!=MODE:raise ValueError('missing all-mark cross scores')
  if set(r['raw'])!=set(KEYS) or set(r['certified_absolute_error'])!=set(KEYS):
   raise ValueError('missing raw/within-bin error')
  f={}
  for k in KEYS:
   l,h=b(r['raw'][k]);eps=rational(r['certified_absolute_error'][k])
   if eps<0:raise ValueError('negative error')
   f[k]=(l-eps,h+eps)
  if f['M'][0]<0:raise ValueError('certify nonnegative bin mass')
  forms[name]=f
 total={n:sum_b(f[n] for f in forms.values()) for n in KEYS}
 mu=div(total['Q'],total['M']); e=div(total['Mk'],total['M'])
 result=div(plus(total['Qk'],neg(times(mu,total['Mk']))),total['M'])
 return result,('positive' if result[0]>0 else 'negative' if result[1]<0 else 'unknown')
def test():
 d=json.loads(Path(__file__).with_name('native48_cut_c4.json').read_text())
 r=d['native_frustrated']; old=b(r['flow'])
 assert old[0]>Q(1,20)
 # Exact gauge-gradient fixture: original C4 oriented x→y lex positive b,
 # and x→a lex positive a, both κ=-1. Their oriented circulation cancels.
 x=(4,5,5,3);mark={x+(1,):-1,x+(0,):-1}
 verified=dict(bins=['-','+'],law='isolated C4 fixture',k='1',probe='gauge-exact two mark',
   mark_digest=mark_digest(mark),base_measure='normalized product S3',denominator_chain='same coupled exact C4')
 rows=[]
 # Use full-law, fixed |endpoint dot| sign bins taken away from the
 # transformed site, hence each bin gauge invariant under this local change.
 for label,f in zip(verified['bins'],r['boxes']):
  raw={**f,'Q':['0','0'],'Qk':['0','0']}
  rows.append(dict(**{a:v for a,v in verified.items() if a!='bins'},bin=label,mode=MODE,
                 raw=raw,certified_absolute_error={a:'0' for a in KEYS}))
 z,sign=evaluate(rows,verified);assert z==(0,0) and sign=='unknown'
 bad0=[dict(q,mode='sum_of_standalone_mark_quadratures') for q in rows]
 bad1=[rows[0],dict(rows[1],denominator_chain='normalized elsewhere')]
 bad2=[dict(rows[0],certified_absolute_error={'M':'0'}),rows[1]]
 bad3=rows[:1]
 for bb in [bad0,bad1,bad2,bad3]:
  try:evaluate(bb,verified)
  except ValueError:continue
  raise AssertionError('fabricated closure accepted')
 try: evaluate(rows,dict(verified,mark_digest=mark_digest({x+(1,):-1})))
 except ValueError:pass
 else:raise AssertionError('wrong roster accepted')
 print(json.dumps(dict(positive_standalone_sum=[float(2*x) for x in old],
  true_coupled_signed_cross_mark=[0,0],strict_sign=sign,invalid_handoffs_rejected=5,
  full_native_row0_marks=len(R[0]),full_native_row0_mark_digest=mark_digest(R[0]),
  no_physical_full_stripe_receipt=True),indent=2))
if __name__=='__main__':test()
