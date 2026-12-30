
import sympy as S, math, numpy as np
x=S.Symbol('x');J=6;C=2*J+6;half=C//2
# rational polynomial on integer intervals
def F(j):
 z=S.Integer(0)
 for k in range(5):
  if j>=k-2:z+=(-1)**k*math.comb(4,k)*(x+2-k)**4/24
 if j>=-half:z-=(x+half)/C
 if j>=half:z+=(x-half)/C
 return S.Poly(S.expand(z),x)
def G(j):
 z=S.Integer(0)
 for k in range(5):
  if j>=k-2:
   y=x+2-k;z+=(-1)**k*math.comb(4,k)*(y**5/5+(k-2)*y**4/4)/6
 return S.Poly(S.expand(z),x)
Fj={j:F(j) for j in range(-half,half)};Gj={j:G(j) for j in range(-2,2)}
def corr(A,B,n):
 out=S.Integer(0)
 for j,a in A.items():
  if j+n not in B:continue
  b=B[j+n].as_expr().subs(x,x+n);p=S.Poly(a.as_expr()*b,x).integrate();out+=p.eval(j+1)-p.eval(j)
 return out
a=[corr(Fj,Fj,n)/16 for n in range(C+1)]
b=[corr(Fj,Gj,n)/16 for n in range(half+3)]
print('g² coeff',a)
print('cross coeff i',b)
# g² periodization a0+2 Σ_{n>=1}a_n cos(np), Re conjugate(g)m_prime=-2 Σb_n sin(np)
for p in [.1,.3,1.2,2.8]:
 n=np.arange(-1000,1001);u=p+2*np.pi*n;h=u/2;ss=np.sinc(h/np.pi)**4;U=np.sinc(C*h/np.pi);sp=4*np.sinc(h/np.pi)**3*(h*np.cos(h)-np.sin(h))/(2*h*h)
 g=(ss-U)/(4*u);m=sp/(4*u);aa=float(a[0])+2*sum(float(a[n])*np.cos(n*p) for n in range(1,len(a)));bb=-2*sum(float(b[n])*np.sin(n*p) for n in range(1,len(b)))
 print(p,'g2',aa,np.dot(g,g),'cross',bb,np.dot(g,m))
