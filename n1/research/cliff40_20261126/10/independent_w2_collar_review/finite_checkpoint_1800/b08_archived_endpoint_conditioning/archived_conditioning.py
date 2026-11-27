"""Exact archived endpoint conditioning diagnostic. No inference or reweighting."""
import gzip,hashlib,itertools,json,zlib,sys
from pathlib import Path
from fractions import Fraction as Q
from decimal import Decimal
from collections import defaultdict
from raw_ward_estimator import DECKS
BASE='2291c8b663eb2d171957ebadaa1867a51ca1c5b8758de1529df5fd541473ed00'
HEAVY='1a206b7050da79d3410791aa82dc4e93304eead3d65b5663985f7a03c8303ff6'
def need(p,msg):
 if not p:raise ValueError(msg)
def read(path,digest):
 b=gzip.decompress(Path(path).read_bytes());need(hashlib.sha256(b).hexdigest()==digest,'archive sha')
 out=[]
 for l in b.splitlines():
  x,c=l.rsplit(b' ',1);need(zlib.crc32(x)==int(c),'archive CRC')
  out.append(json.loads(x,parse_float=Decimal))
 return out
def clip(x,M):return max(-M,min(M,Q(x)))
def wedge(v):return (v[0]*v[3]-v[1]*v[2],v[5]*v[2]-v[4]*v[3])
def poly(f,x,y):
 a=f(x);b=f(y);z=f(tuple((u+v)/2 for u,v in zip(x,y)))
 A=2*(a+b)-4*z; B=b-a-A
 return (A,B,a)
def evalp(p,t):a,b,c=p;return (a*t+b)*t+c
def bounds(p):
 a,b,c=p;t=[Q(0),Q(1)]
 if a and 0<-b/(2*a)<1:t.append(-b/(2*a))
 v=[evalp(p,x) for x in t];return min(v),max(v)
def group(rows):
 # Exact finite archives: marks and weights are decimal representations, not certified numerics.
 n=len(rows);z=sum(w for w,v in rows)/n
 return z,tuple(sum(v[i] for w,v in rows)/n for i in range(6))
def span(a,b):
 pa,pb=(poly(lambda x:wedge(x[:6])[i],(a[1]+(a[0],)),(b[1]+(b[0],))) for i in (0,1))
 d,B=bounds(pa),bounds(pb);z=(min(a[0],b[0]),max(a[0],b[0]))
 h=max(sum(abs(x[i]) for i in range(4)) for x in (a[1],b[1]))
 margin=(d[0] if d[0]>0 else -d[1] if d[1]<0 else 0)
 threshold=Q()
 for k in range(1,21):
  for digit in range(1,10):
   e=Q(digit,10**k)
   if h*e+2*e**2<margin:threshold=max(threshold,e)
 ans=dict(vacuum=z,D_numerator=d,B_numerator=B,known_full_coherent_margin=margin,
  largest_digit_decimal_radius=threshold,coherent_channel_L1_upper=h,d_poly=pa,b_poly=pb)
 if z[0]<=0<=z[1]: ans.update(D_normalized=None,ratio_gate=False)
 else:
  # q=t numerator of degree 2, z=z0+dz t; derivative of q/z^2 is (linear)/z^3.
  def normalized(p):
   A,B,C=p;z0=a[0];dz=b[0]-a[0]
   slope=2*A*z0-B*dz; off=B*z0-2*C*dz
   vv=[Q(0),Q(1)]
   if slope and 0<-off/slope<1:vv.append(-off/slope)
   xs=[evalp(p,t)/(z0+dz*t)**2 for t in vv]
   return min(xs),max(xs)
  ans.update(D_normalized=normalized(pa),B_normalized=normalized(pb),ratio_gate=not d[0]<=0<=d[1])

 return ans
def legacy(path):
 r=read(path,BASE); out={}; selected=[x for x in r if x['beta']==8 and x['kind']=='batch' and x['step'] in range(288,449,32)]
 need(len(selected)==192 and len({(x['seed'],x['step']) for x in selected})==192,'selected complete board')
 for x in selected:
  need((x['N'],x['t'],x['pure_sweeps'],x['batch_size'])==(6,2,256,32),'wrong archived schedule')
  need(float(x['base']['m'])==-1/5184 and [float(z['m']) for z in x['endpoints']]==[-1/2592,0],'wrong archival valence')
 for m,i in [('-1/2592',0),('0',1)]:
  out[m]={}
  for d,name in enumerate(DECKS):
   groups=defaultdict(list)
   for x in selected:
    e=x['endpoints'][i];w=Q(e['sign']);p=[Q(y) for y in itertools.chain(*e['channels'][d])]
    groups[x['hot']].append((w,tuple(w*clip(y,5860000) for y in p)))
   need(all(len(g)==96 for g in groups.values()),'hot/cold imbalance')
   ans=span(group(groups[False]),group(groups[True]))
   ans['max_observed_mark']=max(abs(y) for g in groups.values() for w,p in g for y in p)
   ans['worse_Ward_endpoint_obstruction']='sampling vacuum m=-1/5184 at both valence endpoints; no recorded full-origin pin'
   out[m][name]=ans
 return out
def deep(path):
 r=read(path,HEAVY);out={}
 for a in (819000,819002):
  sets=[[x for x in r if x['seed']==s and 148<=x['step']<=294] for s in (a,a+1)]
  need(all(len(s)==147 for s in sets),'complete fixed deep groups')
  for i,m in enumerate(sets[0][0]['masses']):
   out[m]={}
   for d,name in enumerate(DECKS):
    GS=[]
    for g in sets:
     need(all(x['masses'][i]==m and x['source_sites']==[0,21,111,126] for x in g),'wrong deep source')
     vals=[]
     for x in g:
      w=Q(x['signed_weight'][i]);v=tuple(Q(u) for u in itertools.chain(*x['signed_channels'][i][d]))
      need(abs(w)<=1 and all(abs(vv)<=1 for vv in v),'bad deep bounded mark')
      vals.append((w,v))
     GS.append(group(vals))
    ans=span(*GS);ans['obstruction']='actual four origins, but heavy envelope masses outside original bare beta8 support and not direct protocol'
    out[m][name]=ans
 return out
def main(argv):
 out={'acceptance':'REJECT both archive sources as native signed D endpoint proof',
  'scope':'deterministic cohort mixtures of posted marks only; no likelihood, bounds on population, or CI',
  'early_nearzero_legacy':legacy(argv[1]),'deep_four_origin_envelope':deep(argv[2])}
 print(json.dumps(out,default=str,indent=2))
if __name__=='__main__':main(sys.argv)
