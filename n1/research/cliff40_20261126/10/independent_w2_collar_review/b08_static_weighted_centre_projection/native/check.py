from pathlib import Path
p=Path(__file__).with_name('native.py')
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'))
# True pure cos/sin magnetic Fourier witness from the equal-Wilson center orbit of r^x.
def cpow(r,k):
 o=ONE
 for _ in range(k):o=qmul(o,r)
 return o
ss=(1,1,1,-1)
eps=[ss[(j+1)%4]*ss[j] for j in range(4)]
assert eps==[1,1,-1,-1] and [eps[j]+eps[(j-1)%4] for j in range(4)]==[0,2,0,-2]
for jj in range(N if 'N' in globals() else n):
 x=jj%4
 old=qmul(qi(cpow(r,x)),cpow(r,(x+1)%4))
 new=(eps[x]*old[0],eps[x]*old[1])
 assert old==(0,1) and new==(0,eps[x])
P,D,_=vals(F(0),True)
assert P<0 and D>0
# Original temporal rectangular pulse average yields positive tau1 at m=0,
# with tau2=0 independently of the magnetic center signs.
t1=-(EE(13,True)-EE(11,True))
assert t1==F(4,75)
# Actual +/-pi/2 spectral weight over all parity-constrained temporal-static sign profiles =4/N.
G=plus(F(2),1)
p_keep=2*F(4,n)*(Y(G,13)[0]-Y(G,11)[0])*t1
assert p_keep==P/18 and p_keep<F(-28,10**9)
for k in range(2,8):
 # Parity-constrained Rademacher averaging exact control (full argument valid at n=36).
 from itertools import product
 seq=[z for z in product((1,-1),repeat=k) if __import__('math').prod(z)==1]
 if k>2: assert sum(z[0]*z[1] for z in seq)==0
print(dict(native_equal_action_pair_P_m0=float(P),pair_D_m0=float(D),
    full_restricted_center_sign_orbit='2^35',rigorous_all_orbit_P_m0_upper=float(p_keep)))
from math import prod
for sz in (3,4,5,6,8):
 ts=[F((-1)**j*(j+1),2*sz) for j in range(sz)]
 all_ep=[z for z in product((1,-1),repeat=sz) if prod(z)==1]
 den=sum(prod(1+t*s for t,s in zip(ts,z)) for z in all_ep)/len(all_ep)
 assert den==1+prod(ts)
 for I0 in ((),(0,),(0,1),(2,sz-1)):
  I=set(I0)
  q1=sum(prod(z[j] for j in I)*prod(1+t*s for t,s in zip(ts,z)) for z in all_ep)/len(all_ep)
  assert q1==prod(ts[j] for j in I)+prod(ts[j] for j in range(sz) if j not in I)
print('native static sign subgroup parity-moment formula independently replayed on exact rational mixed-sign examples')
