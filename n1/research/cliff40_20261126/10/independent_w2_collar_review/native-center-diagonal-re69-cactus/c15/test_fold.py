from pathlib import Path
from fractions import Fraction as F
s=Path('radial540.py'); en={'__file__':str(s)};exec(compile(s.read_bytes(),str(s),'exec'),en)
Q,dn,up,cos_i,exp_int=(en[k] for k in ('Q','dn','up','cos_i','exp_int'))
def tail(a,mode):
 N=Z=0; t=F(255,1000)
 for j in range(280):
  cl,ch=F(cos_i(j+1)[0],Q),F(cos_i(j)[1],Q)
  l,h=F(j,400),F(j+1,400)
  if j<102: Z+=up(ch*ch*F(exp_int(up(48*(ch-1)+(a*h if not mode else -a*l)),True),Q))
  else: N+=dn(cl*cl*F(exp_int(dn(48*(cl-1)-a*h),False),Q))
 M=F(1) if not mode else (F(exp_int(up(a*t),True),Q)+F(exp_int(up(-a*t),True),Q))/2
 return N/(N+Z*M)
for a in [F(25,2),F(32,5)]:
 print(a, float(tail(a,0)),float(tail(a,1)))
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2
for m in (0,1):
 cf=tail(F(25,2),m);cr=tail(F(32,5),m)
 print('upper',m,float(1-(1-(1-cf)**6*(1-cr))/ratio))
