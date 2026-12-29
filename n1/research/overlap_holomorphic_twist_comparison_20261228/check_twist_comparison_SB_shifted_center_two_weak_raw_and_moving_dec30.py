"""Independent ordinary SB center-shift check of complete scalar h1 at first weak and raw h0 cross graphs at second.
No actual physical measurement. Run with pinned fan and chain checker paths, or place beside both.
"""
from pathlib import Path
from hashlib import sha256
import runpy,sys
base=Path(__file__).parent
fanfile=Path(sys.argv[1]) if len(sys.argv)>1 else base/'check_twist_comparison_N8_closed_SY_ordinary_double_mixed_fan_full_Cartan_dec29.py'
chainfile=Path(sys.argv[2]) if len(sys.argv)>2 else base/'check_twist_comparison_N8_closed_SY_ordinary_connected_GammaB_Cartan_dec29.py'
assert sha256(fanfile.read_bytes()).hexdigest()=='22183e37695b6f0ff8ace43c66bf91148aecf216aefbb06a2e502ca34eaa5da1'
assert sha256(chainfile.read_bytes()).hexdigest()=='f74f551bb7b95178cbae63f6dea97d695016951099f3de0b52485bf48f9db019'
fan=runpy.run_path(str(fanfile))
exec("""
theta=s.Symbol('theta')
def dp_theta(P,ds0):
 Q=dict(P)
 for end,dir in ds0:
  idx={('x','n'):0,('y','n'):1,('x','m'):2,('y','m'):3}[end,dir]
  R=defaultdict(F)
  for ex,c in Q.items():
   if ex[idx]:
    e=list(ex);e[idx]-=1;R[tuple(e)]+=c*ex[idx]
  Q=dict(R)
 R=defaultdict(F)
 for (a,b,c,d),v in Q.items():R[a+b,c+d]+=v*theta**(a+c)*(theta-1)**(b+d)
 return R
def line_theta(P,ds0):
 out=defaultdict(F)
 for mask in product((0,1),repeat=len(ds0)):
  rp=[v for i,v in enumerate(ds0) if mask[i]]
  rl=[v for i,v in enumerate(ds0) if not mask[i]]
  k=len(rl)
  if not k:
   out[(0,0,0,0)]+=IR*sum(dp_theta(P,rp).values())*6
   continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  N=sum(b=='n' for a,b in rl);M=k-N
  for (pn,pm),c in dp_theta(P,rp).items():out[(N,M,pn,pm)]+=c*log
 return {k:v for k,v in out.items() if v}
def fc(u,v,order):
 acc=F(0)
 for outs in [(u,v),(v,u)]:
  for i,j in product(['p','m'],repeat=2):
   ex1=(outs[0][0]-(i=='p'),outs[0][1]-(i=='m'))
   ex2=(outs[1][0]-(j=='p'),outs[1][1]-(j=='m'))
   if min(ex1)<0 or min(ex2)<0:continue
   a=line_theta(Ppoly(*ex1),ds['p',i]);b=line_theta(Ppoly(*ex2),ds['m',j])
   av=prodavg(a,b)
   polsign=(-1)**((i=='m')+(j=='m'))
   oddsign=parity([order.index(z)for z in [*outs,(1,0),(0,1)]])
   acc+=av*polsign*oddsign
 return s.factor(acc)
Fext=fc((3,0),(0,3),[(0,1),(0,3),(1,0),(3,0)])
Fmix=fc((2,1),(1,2),[(0,1),(1,0),(1,2),(2,1)])
assert Fext.subs(theta,1)==F(1,108) and Fmix.subs(theta,1)==F(1,36)
assert s.expand(Fmix-3*Fext)==0
assert IR not in Fext.free_symbols and IR not in Fmix.free_symbols
print('FAN angular',Fext,Fmix)
""",fan)
chain=runpy.run_path(str(chainfile))
exec("""
theta=sp.Symbol('theta')
def dp_theta(P,ds):
 Q=dict(P)
 for end,dir in ds:
  idx={('x','n'):0,('y','n'):1,('x','m'):2,('y','m'):3}[end,dir]
  R=defaultdict(F)
  for ex,c in Q.items():
   if ex[idx]:
    e=list(ex);e[idx]-=1;R[tuple(e)]+=c*ex[idx]
  Q=dict(R)
 R=defaultdict(F)
 for (a,b,c,d),v in Q.items(): R[a+b,c+d]+=v*theta**(a+c)*(theta-1)**(b+d)
 return R
def line_theta(P,ds):
 out=0
 for mask in product((0,1),repeat=len(ds)):
  rp=[u for i,u in enumerate(ds) if mask[i]];rl=[u for i,u in enumerate(ds) if not mask[i]]
  k=len(rl)
  if not k:
   out+=IR*sum(dp_theta(P,rp).values())*6
   continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  nn=sum(b=='n' for a,b in rl);mm=k-nn
  for (pn,pm),c in dp_theta(P,rp).items():out+=c*log*N**nn*M**mm*Pn**pn*Pm**pm/s**k
 return sp.expand(out)
def poly(a,b,x):return (x*Pn)**a*(x*Pm)**b/(factorial(a)*factorial(b))
def sb(A,B,G):
 acc=0;pair0=[A,B]
 for sh in range(2):
  soft=pair0[sh];spec=pair0[1-sh];d=sh;a=1-sh;b=2
  col=eps(d,b,a)
  for h in ['p','m']:
   specpolidx='m' if h=='p' else 'p'
   se=(spec[0]-(specpolidx=='p'),spec[1]-(specpolidx=='m'))
   if min(se)<0: continue
   for i in ['p','m']:
    ex=(soft[0]-(i=='p'),soft[1]-(i=='m'))
    if min(ex)<0:continue
    ax=line_theta(Ppoly(*ex),[('x','n'if h=='p'else'm'),('y','m'if i=='p'else'n')])
    slot_order=[sh,1-sh] if h=='p' else [1-sh,sh]
    sg=parity(slot_order);polsign=-1 if i=='p' else 1
    acc+=2*col*sg*polsign*avg(ax*poly(*se,theta)*poly(*G,theta-1))
 return sp.factor(acc)
PA=sb((1,0),(1,0),(0,2))/2
PB=sb((1,0),(0,2),(1,0))
PC=sb((2,0),(0,2),(0,0))
assert all(sp.expand(x-y)==0 for x,y in [(PA,-(theta-1)**2/3),(PB,2*(theta-1)**2/3),(PC,2*theta*(theta-2)/3)])
assert PA.subs(theta,1)==PB.subs(theta,1)==0 and PC.subs(theta,1)==F(-2,3)
print('m1 SB /tau coefficients',PA,PB,PC)
def chainlow(h,i,a,b):
 if a+b==2:return chain(h,i,a,b)
 P=Ppoly(a,b);j='m' if i=='p'else'n'
 A=line(P,[('x','n'),('y',j)]);B=line(P,[('x','m'),('y',j)])
 src=sp.expand(8*(1 if i=='p'else -1)*(M*A-N*B)/s**2)
 if a+b==0:assert src==0;return sp.Integer(0)
 P2=sp.expand(src*s**3)
 assert lap_poly(P2)==0 and all(sum(k)==2 for k,c in sp.Poly(P2,N,M,Pn,Pm).terms())
 # PV source harmonic degree -4: -Delta(P2/s^2)=8 P2/s^3, no scalar delta.
 return sp.expand(deriv(P2/(8*s**2),'n'if h=='p'else'm'))
def shifted(h,i,a,b):
 return sum(chainlow(h,i,k,l)*((theta-1)*Pn)**(a-k)*((theta-1)*Pm)**(b-l)/(factorial(a-k)*factorial(b-l)) for k in range(a+1)for l in range(b+1))
def gc(u,v,order):
 acc=0
 for h in ['p','m']:
  spec='m'if h=='p'else'p'
  for soft,specjet in [(u,v),(v,u)]:
   se=(specjet[0]-(spec=='p'),specjet[1]-(spec=='m'))
   if min(se)<0:continue
   specpol=poly(*se,theta)
   for i in ['p','m']:
    ex=(soft[0]-(i=='p'),soft[1]-(i=='m'))
    if min(ex)<0:continue
    val=avg(shifted(h,i,*ex)*specpol)
    outs=[soft,specjet]if h=='p'else [specjet,soft]
    odd=parity([order.index(z)for z in [*outs,(1,0),(0,1)]])
    acc+=odd*val
 return sp.factor(acc)
Gext=gc((3,0),(0,3),[(0,1),(0,3),(1,0),(3,0)])
Gmix=gc((2,1),(1,2),[(0,1),(1,0),(1,2),(2,1)])
assert Gext.subs(theta,1)==F(1,72) and Gmix.subs(theta,1)==F(1,24)
assert sp.expand(Gmix-3*Gext)==0
assert IR not in Gext.free_symbols and IR not in Gmix.free_symbols
print('CHAIN angular',Gext,Gmix)
""",chain)
theta=chain['theta'];sp=chain['sp'];F=chain['F']
fan_ext=fan['Fext'].subs(fan['theta'],theta)
# Prior col/field normalization: fan and chain both ×4 in tau² units; strip S spectator Cartan coefficient −1.
m2=sp.factor(-4*(fan_ext+chain['Gext']))
m2diff=sp.factor(m2-m2.subs(theta,1))
assert m2.subs(theta,1)==F(-5,54) and m2.subs(theta,F(1,2))==F(-1,27)
assert sp.expand(m2diff-(theta-1)**2*(6*theta+1)/18)==0
# m1 difference/t=−(2/3)(theta−1)^2 K because t=−tau.
# Pinned qfast(K)=−delta R/6, hence its contribution to DΔSB/t² is +(theta−1)^2 delta R/9.
drift=(theta-1)**2/9
moved=sp.factor(m2diff+drift)
# independently calculated SC center polynomial in t units is (−1+6theta²−4theta³)delta R/24.
SCdiff=(-1+6*theta**2-4*theta**3-1)/24
assert sp.expand(moved+2*SCdiff)==0
assert m2diff.subs(theta,F(1,2))==F(1,18) and drift.subs(theta,F(1,2))==F(1,36) and moved.subs(theta,F(1,2))==F(1,12)
print('RAW m2 SB/t² coefficient of R',m2)
print('RAW Δm2',m2diff,'m1 drift',drift,'MOVING nonkernel',moved)
print('PASS midpoint raw Δm2=1/18, first-kernel drift=1/36, moving=1/12; full θ Ward agreement')
print('Scope: ordinary shifted cross-root graphs and moving leading projection; not absolute physical local product')
