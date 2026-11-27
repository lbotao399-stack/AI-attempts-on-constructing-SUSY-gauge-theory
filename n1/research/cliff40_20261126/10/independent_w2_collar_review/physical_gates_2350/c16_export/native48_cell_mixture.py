from fractions import Fraction as Q
from native48_rational_gram_api import compute,plus,neg,times,box
import json
def scale(a,c):return times(a,(c,c))
def diff(a,b):return plus(a,neg(b))
def osc(a):return a[1]-a[0]
zero=[0]*4
A=[[7,0,0,0],zero,zero]
r=Q(1,10**6)
def bands(s):
 h=compute(1,A,[[s,0,0,0],[0,s,0,0],[-s,0,0,0]],-1)
 # Atom Ys=Ysk=0; raw M=V+U², M2=V+2U².
 d=lambda a,b:b+14*r*a
 dc=lambda a,b,c,e:d(a*c,a*e+c*b)+a*d(c,e)+c*d(a,b)
 wm=15; dw=14*r
 t=d(56,105*r); tk=d(105,203*r)+dc(56,105*r,wm,dw)
 R=d(wm,dw)
 pad=lambda z,n:plus(h[z],box(0,n))
 out={k:pad(z,b) for (k,z,b) in [('T','Yss',t),('Tk','Yssk',tk),('R','Yk',R)]}
 out['cov']=box(0,osc(out['T'])*osc(out['R'])/4)
 return out
a,b=bands(7),bands(-7)
def mixture(p,aa=a,bb=b):
 q=1-p
 d=plus(scale(aa['Tk'],p),scale(bb['Tk'],q))
 w=plus(scale(aa['cov'],p),scale(bb['cov'],q))
 c=scale(times(diff(aa['T'],bb['T']),diff(aa['R'],bb['R'])),p*q)
 return {'direct':d,'within_cov':w,'between_cov':c,'sum':plus(plus(d,w),c)}
c=mixture(Q(1,2));g=mixture(Q(4,5))
assert c['direct'][0]>0>c['sum'][1]
assert g['sum'][0]>Q(1,4)
# Complement: D_C >= -1785, Cov_C >= -840, between term >= -3360*q.
# q-uniform sign survives with chosen strict q<=1/100000 and external-extra <= 1/8.
q=Q(1,100000)
assert (1-q)*g['sum'][0]-5985*q-Q(1,8)>0
# Same incident-edge likelihood bound and outer cap upper show that these
# narrow actual cells cannot pay the hypothetical complement condition.
assert 2*3**212*r**42<Q(1,10**150)
fmt=lambda d:{k:[float(x) for x in v] for k,v in d.items()}
print(json.dumps(dict(radius=str(r),aligned=fmt(a),anti=fmt(b),equal_mixture=fmt(c),four_to_one_mixture=fmt(g),complement_mass_max=str(q),external_remainder_abs_max='1/8',hypothetical_weights_only=True,actual_union_mass_strict_upper='1e-150'),indent=2))
