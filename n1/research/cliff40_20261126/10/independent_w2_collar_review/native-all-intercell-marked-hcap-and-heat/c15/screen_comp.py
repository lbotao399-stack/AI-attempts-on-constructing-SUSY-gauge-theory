import numpy as np,math,itertools
from fractions import Fraction
exec(__import__('pathlib').Path('refine_float.py').read_text().split('for n in range')[0])
ds={((1,0,5,1),0),((1,0,5,5),0),((1,1,5,0),0),((1,5,5,0),0)}
ff=base+sum((vv[e] for e in ds),np.zeros(7))
# variant of same physical gap: d=2r for still-windowed temporal edges.
def scr(a):
 t=.2527
 cuts=[t,.265,.28,.30,.32,.34,.36,.38,.4,.43,.46,.5,.55,.60,.7]
 step=.0007
 iu=np.arange(0,t,step);ih=np.minimum(iu+step,t); cs=np.cos(iu)
 ys=np.linspace(0,a*t,801)
 res=0.
 for l,h in zip(cuts,cuts[1:]):
  wo=np.arange(l,h,step);wu=np.minimum(wo+step,h); c=np.cos(wu)
  num=np.sum(c*c*np.exp(48*(c-1)-a*wu)*(wu-wo))
  r=np.sin(iu)/np.sin(h)
  B=np.where(np.sin(ih)/np.sin(l)<.95,(1-r*r)/192,0); ms=np.max(np.cosh((1-r[:,None])*a*t+r[:,None]*ys[1:])/np.cosh(ys[:-1])*np.exp(-B[:,None]*(a*t-ys[1:])**2),axis=1)
  den=np.sum(cs*cs*np.exp(48*(cs-1)-a*iu)*ms*(ih-iu))
  res+=num/den
 return res/(1+res)

ratio=1.0225931306283675
for r in (.20,):
 tryall=[]
 for e in [((1,5,0,5),0)]:
  d=2*r; f=ff+vv[e]
  a=.2+2*(f0+f1+f2+f3+f4)+d*f5+(2-d)*f+(2592/1295)*(s+np.sqrt(4*f4+d*d*f5+(4-d*d)*f))**2
  tails=[scr(x) for x in a]
  p=1-(1-math.prod(1-x for x in tails))/ratio
  tryall.append((p,e,a.tolist()))
 print(r, sorted(tryall)[:4],flush=True)
