from fractions import Fraction as F
from math import factorial
import json,re,sys
def calc(d):
 require=lambda b,msg: None if b else (_ for _ in ()).throw(ValueError(msg))
 require(type(d) is dict and set(d)=={'L','mode','observed','z','tag','p','p_target','invariant'},'unexpected or missing field')
 L=d['L']; n=d['observed']; mode=d['mode']
 require(type(L) is int and L>=3 and type(n) is int and 0<n<=4*L**4,'invalid graph')
 require(type(d['invariant']) is bool,'invalid invariant field')
 tag=d['tag']
 require(type(tag) is dict and set(tag)=={'support','sup','mean'} and tag['support']=='verified','tag support unknown')
 def rat(x):
  require(type(x) is str and re.fullmatch(r'[0-9]+(/[1-9][0-9]*)?',x) is not None,'canonical nonnegative rational string required')
  return F(x)
 z,P,T,sup,mean=map(rat,(d['z'],d['p'],d['p_target'],tag['sup'],tag['mean']))
 require(z>=0 and 0<P<=1 and 0<T<=1 and 0<mean<=sup,'invalid rational bound')
 B=sup/mean
 def exp_up(x):
  require(0<=x<=32,'global likelihood bound exceeds exact budget scope')
  term=s=F(1)
  for k in range(1,129):
   term*=x/k; s+=term
  q=x/129
  return s+term*q/(1-q)
 if mode=='full':
  require(n==4*L**4,'full graph count mismatch')
  r=3*L**4+1; price=2*z*(r if d['invariant'] else n)
  if price>32:
   # exp(price)>=1+price gives a rigorous rejection when it alone exceeds budget.
   require(B*P*(1+price)>T,'outside exact exponential scope: no certification')
   return {'verdict':'BOUND_EXCEEDS_TARGET','edges':n,'cycles':r,'log_graph_price':str(price)}
  cap=exp_up(price)
 elif mode in ('su2_loop','adjoint_loop'):
  require(n==4 and z==F(183,50) and d['invariant'],'requires one verified observed four-edge loop at z=183/50')
  def bessel(n):
   t=(z/2)**n/factorial(n); s=t
   for k in range(1,25): t*=z*z/(4*k*(k+n)); s+=t
   q=z*z/(4*25*(25+n))
   return s,s+t*q/(1-q)
  L1,U1=bessel(1)
  u={j:j*j*(bessel(j)[1]/L1)**4 for j in range(2,13)}
  q=F(13,12)**2*(z/26)**4
  D=sum(u[j] for j in (range(2,13) if mode=='su2_loop' else range(3,13,2)))+u[12]*q/(1-q)
  fence=F(72240 if mode=='su2_loop' else 8319,100000)
  require(D<fence<1,'invalid convolution certificate')
  cap=(1+fence)/(1-fence)
 else:
  raise ValueError('unknown mode')
 return {'verdict':'CONDITIONAL_BOUND_MEETS_TARGET' if B*P*cap<=T else 'BOUND_EXCEEDS_TARGET','graph_cap':str(cap),'probability_cap':str(min(1,B*P*cap))}
def safe(d):
 try: return calc(d)
 except (ValueError,ZeroDivisionError) as e:return {'verdict':'REJECT_INPUT','reason':str(e)}
if __name__=='__main__':
 if len(sys.argv)>1:
  d=json.load(open(sys.argv[1])); print(json.dumps(safe(d)));sys.exit(0)
 t={'L':12,'mode':'su2_loop','observed':4,'z':'183/50','tag':{'support':'verified','sup':'2','mean':'1'},'p':'1/1000000','p_target':'1/10000','invariant':True}
 cases=[t,{**t,'mode':'adjoint_loop'},{**t,'mode':'full','observed':4*12**4},{**t,'tag':{**t['tag'],'support':'unknown'}},{**t,'mode':'full','observed':4*12**4,'invariant':False}]
 out=list(map(safe,cases))
 assert [x['verdict'] for x in out]==['CONDITIONAL_BOUND_MEETS_TARGET','CONDITIONAL_BOUND_MEETS_TARGET','BOUND_EXCEEDS_TARGET','REJECT_INPUT','BOUND_EXCEEDS_TARGET']
 for x in out: print(json.dumps(x))
