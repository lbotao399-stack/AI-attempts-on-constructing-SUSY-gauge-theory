from fractions import Fraction as F
import json,sys
labels=('sum','electric','magnetic')
lags=('11','13')
class I:
 def __init__(self,l,r=None):
  self.l=F(l);self.r=F(l if r is None else r)
  if self.l>self.r: raise ValueError("invalid interval")
 def __add__(self,b):return I(self.l+b.l,self.r+b.r)
 def __neg__(self):return I(-self.r,-self.l)
 def __sub__(self,b):return self+-b
 def __mul__(self,b):
  z=[x*y for x in (self.l,self.r) for y in (b.l,b.r)]
  return I(min(z),max(z))
 def pair(self):return [str(self.l),str(self.r)]
required={'N':36,'mass':'1/2592','K0':'1/1547934105600','AP':True,'same_original_Z':True,'law':'full_native_W_Pf'}
def run(r):
 for k,v in required.items():
  if r.get(k)!=v:raise ValueError('incompatible protocol '+k)
 data=r['readouts']
 if set(data)!=set(labels):raise ValueError('missing complete three-source probe')
 q={}
 for f in labels:
  q[f]={}
  if set(data[f])!=set(lags):raise ValueError('wrong lag set')
  for t in lags:
   if set(data[f][t])!={'c1','c2'}:raise ValueError('missing projected readout')
   q[f][t]=[I(*data[f][t][k]) for k in ('c1','c2')]
 for t in lags:
  for sign in (-1,1):
   # Factor 1/2 common to all signed-chiral moments, omit in Gram gates.
   m={f:q[f][t][1]+I(sign)*q[f][t][0] for f in labels}
   if any(a.r<0 for a in m.values()):raise ValueError('negative chiral moment')
   if m['sum'].l>2*(m['electric'].r+m['magnetic'].r):raise ValueError('incompatible chiral Gram')
 a={f:(q[f]['11'][1]-q[f]['13'][1])*I('1/2') for f in labels}
 c={f:(q[f]['13'][0]-q[f]['11'][0])*I('1/2') for f in labels}
 if any(z.r<0 for z in a.values()):raise ValueError('negative positive derivative Gram')
 p=(a['sum']*(c['electric']-c['magnetic'])-(a['electric']-a['magnetic'])*c['sum'])*I('1/2')
 eps=F(1,2**53); middle=p+I(-eps,eps)
 return {'P_physical':p.pair(),'P_middle':middle.pair()}
def selftest():
 from math import factorial
 # One native-form analytic synthetic gap: exp(E)=2, two spin chiralities.
 # No numerical physical readout is claimed.
 vec={'sum':(2,1),'electric':(1,1),'magnetic':(1,0)}
 def datum(k,v):
  plus,minus=v
  x=F(2)**k;y=1/x
  g=(x+y)*(plus**2+minus**2)
  h=-(x-y)*(plus**2-minus**2)
  return {'c1':[str(h)]*2,'c2':[str(g)]*2}
 d={**required,'readouts':{f:{t:datum(18-int(t),v) for t in lags} for f,v in vec.items()}}
 out=run(d); lo,hi=map(F,out['P_physical']); clo,chi=map(F,out['P_middle'])
 assert lo==hi!=0 and clo<lo<chi
 d['readouts']['sum']['11']['c2']=['-1000000']*2
 try:run(d)
 except ValueError:pass
 else:raise AssertionError('invalid Gram accepted')
 ep=F(1,2**48); H=F(1,256)
 assert 3*H*ep+2*ep**2 < F(1,2**54)
 print('exact 12-observable directed contractor and bad chiral-Gram rejection passed')
if __name__=='__main__':
 if sys.argv[1]=='--self-test':selftest()
 else:
  with open(sys.argv[1]) as f: print(json.dumps(run(json.load(f)),sort_keys=True))
