from pathlib import Path
from hashlib import sha256
import sys,json
pin=Path(sys.argv[1])
assert sha256(pin.read_bytes()).hexdigest()=='e854c0be237ac57f6c2c7745ec88152abfbfdfb92af9815e4791d96084878e1a'
arg=sys.argv[2];sys.argv=[str(pin),arg];exec(pin.read_text().split('full_entry_res=value(p,q,validate=True)[2]')[0])
for sig in (-1,1):
 for tau in (-1,1):
  pa,oa=value(sig*p,tau*q);pb,ob=value(p,q)
  assert abs(pa-pb)<1e-12 and abs(oa-sig*tau*ob)<1e-13
n=20
z=np.arange(1,n+1)*np.pi/(n+1);xs=np.cos(z);ws=2*np.sin(z)**2/(n+1)
ts,tw=leggauss(n);tw=tw/2
N1=D1=0.
for a,u in zip(xs[xs>0],ws[xs>0]):
 q=np.array([a,0.,0.,np.sqrt(1-a*a)])
 for b,v in zip(xs[xs>0],ws[xs>0]):
  f=np.sqrt(1-b*b)
  for z,w in zip(ts,tw):
   r=np.array([b,f*np.sqrt(1-z*z),0.,f*z])
   P,O=value(q,r); c=float(np.sum(q*r))
   A=np.exp(8*(c-9))*np.cosh(8*(3*a+5*b))
   B=np.exp(8*(-c-9))*np.cosh(8*(3*a-5*b))
   D1+=2*u*v*w*P*(A+B)
   N1+=2*u*v*w*P*O*(A-B)
R=integrate('20')
assert abs(D1-R['W_times_P_relative'])<1e-15 and abs(N1-R['W_times_raw_mark_relative'])<1e-17
print(json.dumps(dict(status='PASS_CONDITIONAL_NUMERIC_CROSSCHECK',fold_nodes=n**3//4,original_nodes=n**3,center_fold_ratio=N1/D1,unfolded_ratio=R['normalised_adjacent'],same_law_active_center_exterior=True),indent=2))
