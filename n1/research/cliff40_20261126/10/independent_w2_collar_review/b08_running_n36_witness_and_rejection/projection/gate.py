from fractions import Fraction as F
import sys, json
def pair(x):
 a,b=map(F,x);assert a<=b
 return a,b
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def mul(x,y):
 p=[a*b for a in x for b in y];return min(p),max(p)
def square(x):
 return (0 if x[0]<=0<=x[1] else min(x[0]**2,x[1]**2),max(x[0]**2,x[1]**2))
def bound(x):return max(abs(x[0]),abs(x[1]))
def floor(x):return 0 if x[0]<=0<=x[1] else min(abs(x[0]),abs(x[1]))
def gate(d,allow_test=False):
 N=d.get('N',0);t=d.get('t',0)
 if type(N) is not int or N<36 or N%3 or t!=N//3 or d.get('beta_rule')!='4*log(N)' or d.get('boundary')!='periodic_spatial_AP_time' or d.get('normalization')!='original_signed_raw_independent_products':
  return {'accepted':False,'reason':'LAW_MISMATCH'}
 if 'm' not in d or abs(F(d['m']))>F(1,2592): return {'accepted':False,'reason':'MASS_CAP_MISMATCH'}
 if not allow_test and d.get('scope')!='audited_full_signed_integral':
  return {'accepted':False,'reason':'NO_PHYSICAL_INPUT_ATTESTATION'}
 fields=('c1-','c1','c1+','c2-','c2','c2+','tau1','tau2')
 if any(k not in d.get('box',{}) for k in fields):
  return {'accepted':False,'reason':'MISSING_CURRENT_OR_ELECTRIC_BOX'}
 c1m,c1,c1p,c2m,c2,c2p,u,w=(pair(d['box'][k]) for k in fields)
 a=mul(add(c1p,neg(c1m)),(F(1,2),)*2);b=mul(add(c2p,neg(c2m)),(F(1,2),)*2)
 W=add(mul(c1,a),neg(mul(c2,b)))[0]
 B=bound(add(neg(mul(c2,a)),neg(mul(c1,b))))
 M=add(square(a),square(b))[1]
 pi=bound(add(mul(a,u),neg(mul(b,w))))
 sig=floor(add(mul(b,u),mul(a,w)))
 eta=F(d['eta']);assert eta>0
 ok= W>0 and sig>0 and pi*(N*M+eta*B)<eta*W*sig
 return {'accepted':bool(ok),'reason':'PROJECTIVE_TEST_PASSED' if ok else 'NO_STRICT_PROJECTIVE_MARGIN',
         'W_lo':str(W),'abs_B_hi':str(B),'M_hi':str(M),'abs_pi_hi':str(pi),'abs_sigma_lo':str(sig),
         'test_only':allow_test}
if len(sys.argv)>1:
 print(json.dumps(gate(json.load(open(sys.argv[1]))),sort_keys=True))
else:
 d=dict(N=36,t=12,beta_rule='4*log(N)',boundary='periodic_spatial_AP_time',normalization='original_signed_raw_independent_products',
        scope='algebra_test',m='0',eta='1/10',box={k:(v,v) for k,v in zip(('c1-','c1','c1+','c2-','c2','c2+','tau1','tau2'),('2','3','4','3','3','3','0','1'))})
 assert gate(d,True)['accepted']
 assert not gate(d)['accepted']
 for k,v in [('N',18),('t',6),('beta_rule','8'),('normalization','absolute_Pf')]:
  assert gate(dict(d,**{k:v}),True)['reason']=='LAW_MISMATCH'
 for field in ('tau1','tau2'):
  b=d['box'].copy();b.pop(field);assert gate(dict(d,box=b),True)['reason']=='MISSING_CURRENT_OR_ELECTRIC_BOX'
 for u,v in [('1','0'),('0','0'),('1/121','1')]:
  b=dict(d['box'],tau1=(u,u),tau2=(v,v)); assert not gate(dict(d,box=b),True)['accepted']
 print('exact algebra tests pass; actual N36 signed numerator/denominator source evidence absent, no physical witness')
