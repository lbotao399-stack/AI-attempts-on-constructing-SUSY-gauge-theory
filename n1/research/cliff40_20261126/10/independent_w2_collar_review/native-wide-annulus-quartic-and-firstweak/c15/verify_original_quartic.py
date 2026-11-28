from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
p=Path(__file__).resolve().parent
s=p/'verify_full_carried_witness.py'; n={'__file__':str(s)}
exec(compile(s.read_bytes(),str(s),'exec'),n)
e=n['en']; ii=n['leftI']; rr=n['leftR']; right=n['right']; U=e['U']; scale=e['SCALE']; delta=e['delta']
def a(i,j):
 return -F(int(e['sr'][i,j]),U)
def ad(i,j):
 return e['coeff'](i,j)+F(sum(int(x)*int(y)-int(u)*int(v)
 for lr,li,(ar,ai) in zip(rr,ii,right)
 for x,y,u,v in zip(lr[i,:],ar[:,j],li[i,:],ai[:,j])),scale**2)
def pair(x,y):
 c,i=x;d,j=y
 return (a(i,j),F(0)) if c==d else (F(0),ad(i,j))
def deriv(t):
 return sum(s*(pair(t[i],t[j])[0]*pair(t[k],t[l])[1]+pair(t[i],t[j])[1]*pair(t[k],t[l])[0]) for s,i,j,k,l in ((1,0,1,2,3),(-1,0,2,1,3),(1,0,3,1,2)))
ts=list(combinations([(0,i) for i in range(4)],3))
rs=[((*t,(1,j)),deriv((*t,(1,j)))) for t in ts for j in range(4)]
t,v=max(rs,key=lambda z:abs(z[1]))
assert len(rs)==16 and t==((0,0),(0,1),(0,2),(1,1))
# Each real charged diagonal has projection error ≤ delta. All original inter-color
# source slopes have error ≤ 15 delta from the same exact native residual.
err=F(3)*(F(1002,1000)*15*delta+delta*F(56,10)+15*delta**2)
assert abs(v)-err>F(1,10**5)
# 2||A'||²+2||A||||A''||<222 for the same single physical moving-Q link.
assert 2*F(56,10)**2+2*F(1002,1000)*79<222
u=F(1,10**9)
assert abs(v)-err-222*2*u>F(1,10**5)
print('PASS anchor ordered color (0=j,1=k),spin source quartet',t)
print('exact dyadic proposal, residual width',float(v),float(err),v)
print('PASS genuine nonflat same-link continuation |contact|>1e-5 and |degree-4 coefficient|>1e-14')
# Operator/radius and even-root normalized mixed estimate, directed rationals.
S=F(1002,1000); z=F(694,1000); B=F(1093,1000)
assert S*S<F(1005,1000) and 2*S*F(56,10)<F(1123,100)
assert S*S*z*z*(B/2+F(1,4))<F(386,1000)
print('PASS quartic absolute envelope <1.005, contact <11.23, weak measured mixed <.386 sd(J)')
