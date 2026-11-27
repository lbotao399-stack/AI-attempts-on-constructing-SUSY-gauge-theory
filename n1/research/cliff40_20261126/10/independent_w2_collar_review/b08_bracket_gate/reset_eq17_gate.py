from fractions import Fraction as Q
import json,hashlib,re
HEAD='6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8'
LEAN='b379615f559643d30b49fb2e05e1efb83d755fc8'
FIELDS={'native_stripe','base','target','dial','leg','beta_noise','penalty','clip_direct','background','activity_target','activity_lower','contrast_lower','activity_slope','continuity'}
def dg(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def rat(s):
 if type(s) is not str or not re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*)?',s):raise ValueError('exact rational required')
 return Q(s)
def iv(x):
 if not isinstance(x,list) or len(x)!=2:raise ValueError('exact interval required')
 a,b=map(rat,x)
 if a>b:raise ValueError('reversed endpoint')
 return a,b
def mul(a,b):
 p=[x*y for x in a for y in b];return min(p),max(p)
def check(packet,trust):
 def must(g,text):
  if not g:raise ValueError(text)
 try:
  scope=packet['scope']; data=packet['fields']
  must(set(scope)=={'head','lean','history','stage','template','mass_interval'} and scope['head']==HEAD and scope['lean']==LEAN,'wrong source pins')
  must(all(type(scope[k]) is str and scope[k] for k in ('history','stage','template')),'missing actual history identity')
  iv(scope['mass_interval'])
  must(set(data)==FIELDS,'missing required original field(s); never impute zero')
  law=dg(scope)
  for kind,item in data.items():
   must(set(item)=={'value','receipt'},kind+' receipt format')
   must(trust.get(item['receipt'])==dict(kind=kind,scope=law,result=dg(item['value'])),kind+' missing verified same-history receipt')
  D={k:v['value'] for k,v in data.items()}
  st=D['native_stripe']; must(set(st)=={'side','volume','marked_links','price_over_h2','h'} and type(st['side']) is int and st['side']>0 and st['side']%2==0 and st['volume']==st['side']**4 and st['marked_links']==st['volume']//2 and rat(st['price_over_h2'])==Q(st['volume'],4),'wrong native stripe geometry')
  h=iv(st['h'])
  b=iv(D['base']); T=rat(D['target']); dlo,dhi=iv(D['dial'])
  e=iv(D['leg']); j=iv(D['beta_noise']); p=iv(D['penalty']); c=iv(D['clip_direct']); bg=iv(D['background'])
  at=iv(D['activity_target']); al=iv(D['activity_lower']); cl=iv(D['contrast_lower']); gs=rat(D['activity_slope'])
  must(e[0]>0 and h[0]>0 and j[0]>=0 and p[0]>0 and c[0]>0,'invalid sensor or kernel parameters')
  must(e[0]>=c[0]*Q(st['volume'],4)*h[0]**2,'native leg lower does not pay stripe')
  must(dlo<=T-b[1] and T-b[0]<=dhi,'target correction outside conditional interval')
  must(D['continuity']=='verified-on-entire-dial' and e[0]+gs>0,'continuity or positive correction gain unresolved')
  negative_upper=mul((b[0]+dlo,b[1]+dlo),e)[1]+bg[1]+al[1]-cl[0]
  k=mul(j,p); ratio=k[0]/c[1],k[1]/c[0]
  positive_lower=mul((T-ratio[1],T-ratio[0]),e)[0]+bg[0]+at[0]
  must(negative_upper<0,'actual lower-face negative margin not proved')
  must(positive_lower>0,'Eq17 strict positive residual margin not proved')
  return dict(status='ONE_SIDED_RESET_NONEMPTY_ON_CERTIFIED_DOMAIN',negative_upper=str(negative_upper),eq17_positive_lower=str(positive_lower),gain_lower=str(e[0]+gs),ratio_hi=str(ratio[1]))
 except (ValueError,TypeError,KeyError,ZeroDivisionError) as e:return dict(status='BLOCKED',reason=str(e))
