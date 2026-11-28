import numpy as np,re,ast,math,itertools,pathlib
z=pathlib.Path('result.log').read_text()
vv={}
for l in z.splitlines():
 if l.startswith('((') and ' [0.' in l:
  e,x=l.split(' [',1);vv[ast.literal_eval(e)]=np.array(ast.literal_eval('['+x))
ax=[e for e in vv if sum(t!=0 for t in e[0][1:])==1]
dia=sorted(set(vv)-set(ax))
assert len(ax)==6 and len(dia)==12
f0=np.array([.147092]+[.155454]*6)
f1=np.array([.012756,.043024,.043177,.040710,.040786,.040734,.040763])
f2=np.array([.011478,.036100,.036990,.039778,.039079,.036157,.036927])
f3=np.array([.011524,.037764,.035994,.036894,.036858,.040409,.039071])
f4=np.array([.015571]+[.037243]*6)
f5=np.array([.032156]+[.084472]*6)
base=np.sum([vv[e] for e in ax],axis=0)
pre=.2+2*(f0+f1+f2+f3+f4)+.2*f5
s=2*(np.sqrt(f0)+np.sqrt(f1)+np.sqrt(f2)+np.sqrt(f3))
ratio=1.006**2*1.005*1278/1265*1.001**2
def drift(f):
 return pre+1.8*f+(2592/1295)*(s+np.sqrt(4*f4+.04*f5+3.96*f))**2
def tail(a):
 t=.253
 cuts=[t,.275,.30,.335,.365,.40,.45,.50,.6,.7]
 step=.001
 iu=np.arange(0,t,step);ih=iu+step; cs=np.cos(iu)
 ys=np.linspace(0,a*t,1001)
 res=0.
 for l,h in zip(cuts,cuts[1:]):
  wu=np.arange(l+step,h+step/10,step); c=np.cos(wu)
  num=np.sum(c*c*np.exp(48*(c-1)-a*wu))
  r=np.sin(iu)/np.sin(h)
  # y in [0,D], calculate rigorous-structure mesh majorant (float screening only).
  ms=np.max(np.cosh((1-r[:,None])*a*t+r[:,None]*ys[1:])/np.cosh(ys[:-1]),axis=1)
  den=np.sum(cs*cs*np.exp(48*(cs-1)-a*iu)*ms)
  res+=num/den
 return res/(1+res)
for n in range(4,6):
 best=None
 # First screen by cheaper drift norm combinations.
 comb=sorted([(np.sum(drift(base+sum((vv[e] for e in sub),np.zeros(7)))*[4,1,1,1,1,1,1]),sub) for sub in itertools.combinations(dia,n)])[:10]
 for miss,sub in comb:
  a=drift(base+sum((vv[e] for e in sub),np.zeros(7))); tails=[tail(x) for x in a]
  p=1-(1-math.prod(1-x for x in tails))/ratio
  if best is None or p<best[0]:best=(p,sub,a,tails)
 print(n,best,flush=True)
