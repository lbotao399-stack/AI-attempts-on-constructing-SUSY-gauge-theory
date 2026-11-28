from pathlib import Path
s=Path('verify_correlated_caps.py').read_text()
exec(compile(s[:s.index("for delta in")],'<prior native measured exact transfer>', 'exec'))
def per(bb,tt,cxr,cyr):
 return (bb+bA*h*cxr+Brest*inv*(cyr+a0*h*cxr),
         tt+tA*h*cxr+Trest*inv*(cyr+a0*h*cxr))
b7,t7=per(F('.00643'),F('.00492'),F('.00167'),F('.0036'))
b8,t8=per(F('.00687'),F('.00632'),F('.00112'),F('.0058'))
print('directed native linear coefficients',float(b7*t7),float(b8*t8))
def chk(r,s):
 r=F(r);s=F(s);m=2*max(r,s)
 delta=2*(b7*t7*r+b8*t8*s)+Bnew*Tnew*Kh*m*m/(1-Kh*m)
 # Also choose old whole-block cap norm bound if stronger.
 delta=min(delta,Bnew*Tnew*m/(1-Kh*m))
 du=u+delta
 def tr(x,err):
  return max(F(0),sqrt_bounds(x[0])[0]-err*B)**2/T,(sqrt_bounds(x[1])[1]+err*B)**2*T
 pp=tr(P,F(1415,1000)*du);vv=tr(V,du);nn=tr((Q[0]-N0**2,Q[1]),du)
 lo=(1-odd*odd)*pp[0]+vv[0]-nn[1];hi=pp[1]+vv[1]-nn[0]
 return lo,hi,delta
for rr,ss in [('.13','.13'),('.16','.11'),('.17','.10'),('.18','.09'),('.2','.07'),('.21','.06'),('.22','.05'),('.24','.04'),('.25','.02')]:
 l,h,d=chk(rr,ss)
 print(rr,ss,float(d),float(l),float(h))
roster=[(F(r),F(s)) for r,s in [('.13','.13'),('.16','.11'),('.17','.10'),('.18','.09'),('.2','.07'),('.21','.06'),('.22','.05'),('.24','.04'),('.25','.02')]]
assert all(chk(r,s)[1]<F('-8.78e-9') for r,s in roster)
def expu(x,n=45):
 return sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1))
def radial(lo,hi):
 E=F(3,5)*(hi**5-lo**5)/(hi**3-lo**3)
 return F(7,11)*(1-hi**2/6)**2*(hi**3-lo**3)/3/expu(24*E)
ell=F('.0454')+2*F('.00653')**2/(1-2*F('.059'))
def pfl(rad):
 x=2*rad*ell
 return 8*x/(1-x)
lo=F(0); part=[]
for r,s in roster:
 w=radial(lo,r)*radial(F(0),s)/expu(pfl(max(r,s)))
 part.append(w);lo=r
full=F('.0032')**2*expu(pfl(F(1)))*Z
base=part[0]/full; cover=sum(part)/full
assert cover>F('.009') and base>F('.0045')
print('native old symmetric actual conditional probability lower sharpened',float(base))
print('native anisotropic union actual conditional probability lower',float(cover))
wmax=max(chk(r,s)[2] for r,s in roster)
assert wmax<F('.000023791')
# SAME uniform bound for connected mixture over the whole union; no averaging
# per-rectangle signs. Reapply norm and covariance estimates directly.
def tr(x,err):
 return max(F(0),sqrt_bounds(x[0])[0]-err*B)**2/T,(sqrt_bounds(x[1])[1]+err*B)**2*T
du=u+wmax;pp=tr(P,F(1415,1000)*du);vv=tr(V,du);nn=tr((Q[0]-N0**2,Q[1]),du)
lo=(1-odd*odd)*pp[0]+vv[0]-nn[1];hi=pp[1]+vv[1]-nn[0]
assert F('-3.316e-6')<lo<hi<F('-8.78e-9')
print('actual total union connected bound (not averaged per-band signs)',float(lo),float(hi))
