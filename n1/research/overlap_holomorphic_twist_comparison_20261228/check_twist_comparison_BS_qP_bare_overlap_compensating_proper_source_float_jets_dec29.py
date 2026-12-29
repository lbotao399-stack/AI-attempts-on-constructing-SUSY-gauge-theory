import numpy as np, sys
exec("import numpy as np, sys\nI=1j\nsig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]\nZ=np.zeros((2,2),complex);Id2=np.eye(2,dtype=complex)\nG=np.array([np.block([[Z,-1j*a],[1j*a,Z]]) for a in sig]+[np.block([[Z,Id2],[Id2,Z]])])\nId=np.eye(4,dtype=complex)\nn=np.array([-1j,-1,0,0]);m=np.array([0,0,1j,-1]);pn=np.array([1j/2,-1/2,0,0]);pm=np.array([0,0,-1j/2,-1/2])\nB=pn**2*G[:,1,2]\nassert np.max(abs(B+n/4))<1e-15\ndef gam(s):return np.einsum('...a,aij->...ij',s,G)\ndef free(p):\n s=np.sin(p); W=(1-np.cos(p)).sum(axis=-1)-1\n om=np.sqrt(W**2+(s*s).sum(axis=-1))\n A=W[...,None,None]*Id+1j*gam(s)\n V=A/om[...,None,None]\n # stable inverse tangent at small p: omega+W=s²/(omega-W)\n den=om+W; den=np.where(np.real(W)<0,(s*s).sum(axis=-1)/(om-W),den)\n dinv=Id-1j*gam(s)/den[...,None,None]\n return V,om,dinv\ndef ext(q):\n s=np.sin(q);W=(1-np.cos(q)).sum()-1;om=np.sqrt(W**2+(s*s).sum())\n V=(W*Id+1j*gam(s))/om\n return V,om,(Id+1j*gam(s)/(om-W))[:,3]\ndef F(k,q):\n p=k+q\n VP,op,DP=free(p)\n VQ,oq,IQ=ext(q)\n sn=np.sin(k)@n;sm=np.sin(k)@m\n hk=2*np.sin(k/2);ck=np.cos(k/2);K=(hk*hk).sum(axis=1)\n vg=-1j*ck*(sn[:,None]*m-sm[:,None]*n)/K[:,None]\n cN=-1j*sn;cM=-1j*sm;sN=1j*(np.sin(p)@n)\n d0=np.zeros(len(k),complex);d1=d0.copy()\n for nu in range(4):\n  angle=k[:,nu]/2+q[nu]\n  val=np.cos(angle)[:,None,None]*G[nu]-1j*np.sin(angle)[:,None,None]*Id\n  valh=np.cos(angle)[:,None,None]*G[nu]+1j*np.sin(angle)[:,None,None]*Id\n  D1=(val+VP@valh@VQ)/(2*(op+oq)[:,None,None])\n  z=-(DP@D1@IQ)\n  # co/color from literal P row exact table\n  d0+=vg[:,nu]*(-cN*z[:,2])/6\n  d1+=vg[:,nu]*(cN*cM*z[:,2]-cN*cN*z[:,3]+sN*cN*z[:,3]-sN*cM*z[:,2])/6\n return d0,d1\ndef evaluate(N,h,avg=False):\n qbase=np.pi/N*np.ones(4)\n summ=np.zeros(2,complex)\n # gauge periodic harmonic omitted\n ii=np.arange(N**4)\n for off in range(0,len(ii),4096):\n  j=ii[off:off+4096]\n  # omit k=0 (true harmonic)\n  j=j[j!=0]\n  ix=np.stack([(j//N**a)%N for a in range(4)],axis=1)\n  k=2*np.pi*np.where(ix<=N//2,ix,ix-N)/N\n  vals=np.zeros((2,len(k)),complex)\n  for q0 in ([qbase,-qbase] if avg else [qbase]):\n   fp=F(k,q0+h*B)[0];fm=F(k,q0-h*B)[0]\n   vals[0]+=(-1j)*(fp-fm)/(2*h)\n   fpp=F(k,q0+h*B+h*pm)[1];fpm=F(k,q0+h*B-h*pm)[1];fmp=F(k,q0-h*B+h*pm)[1];fmm=F(k,q0-h*B-h*pm)[1]\n   vals[1]+=-(fpp-fpm-fmp+fmm)/(4*h*h)\n  summ+=vals.sum(axis=1)\n return summ/(N**4*(2 if avg else 1))\n")
# Taylor slot order [0,u,v,uv], no factorial on mixed ordinary coefficient.
class J:
 __array_priority__=10000
 def __init__(self,a):
  self.a=a
 @staticmethod
 def const(z):
  z=np.asarray(z,dtype=complex);return J([z,np.zeros_like(z),np.zeros_like(z),np.zeros_like(z)])
 def __add__(self,o):
  if not isinstance(o,J):o=J.const(o)
  return J([a+b for a,b in zip(self.a,o.a)])
 __radd__=__add__
 def __neg__(self):return J([-a for a in self.a])
 def __sub__(self,o):return self+(-o if isinstance(o,J) else -J.const(o))
 def __rsub__(self,o):return -self+o
 def __mul__(self,o):
  if not isinstance(o,J):o=J.const(o)
  a,b,c,d=self.a;e,f,g,h=o.a
  return J([a*e,b*e+a*f,c*e+a*g,d*e+b*g+c*f+a*h])
 __rmul__=__mul__
 def __matmul__(self,o):
  if not isinstance(o,J):o=J.const(o)
  a,b,c,d=self.a;e,f,g,h=o.a
  return J([a@e,b@e+a@f,c@e+a@g,d@e+b@g+c@f+a@h])
 def ana(self,f,df,ddf):
  a,b,c,d=self.a
  return J([f(a),df(a)*b,df(a)*c,df(a)*d+ddf(a)*b*c])
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3)
 def __truediv__(self,o):return self*(o.inv() if isinstance(o,J) else 1/o)
 def sin(self):return self.ana(np.sin,np.cos,lambda x:-np.sin(x))
 def cos(self):return self.ana(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x))
 def sqrt(self):return self.ana(np.sqrt,lambda x:1/(2*np.sqrt(x)),lambda x:-1/(4*x**1.5))
 def take(self,fn):return J([fn(a) for a in self.a])
def gj(x):return x.take(gam)
def scal(x):return x.take(lambda a:a[...,None,None])
def frj(p):
 s=p.sin();W=(1-p.cos()).take(lambda a:a.sum(axis=-1))-1
 ss=(s*s).take(lambda a:a.sum(axis=-1));om=(W*W+ss).sqrt()
 V=(scal(W)*Id+1j*gj(s))/scal(om)
 den=om+W; alt=ss/(om-W)
 mask=np.real(W.a[0])<0
 den=J([np.where(mask,b,a) for a,b in zip(den.a,alt.a)])
 DI=Id-1j*gj(s)/scal(den)
 return V,om,DI
def exj(q):
 s=q.sin();W=(1-q.cos()).take(lambda a:a.sum(axis=-1))-1
 ss=(s*s).take(lambda a:a.sum(axis=-1));om=(W*W+ss).sqrt()
 V=(scal(W)*Id+1j*gj(s))/scal(om)
 IQ=(Id+1j*gj(s)/scal(om-W)).take(lambda a:a[:,3])
 return V,om,IQ
def FF(k,q0):
 q=J([q0,B,pm,np.zeros(4,complex)])
 p=q+k
 VP,op,DP=frj(p)
 VQ,oq,IQ=exj(q)
 sn=np.sin(k)@n;sm=np.sin(k)@m
 hk=2*np.sin(k/2);ck=np.cos(k/2);K=(hk*hk).sum(axis=1)
 vg=-1j*ck*(sn[:,None]*m-sm[:,None]*n)/K[:,None]
 cN=-1j*sn;cM=-1j*sm;sN=1j*p.sin().take(lambda a:a@n)
 d0=J.const(np.zeros(len(k),complex));d1=J.const(np.zeros(len(k),complex))
 for nu in range(4):
  angle=q.take(lambda a:a[nu])+k[:,nu]/2
  val=scal(angle.cos())*G[nu]-1j*scal(angle.sin())*Id
  valh=scal(angle.cos())*G[nu]+1j*scal(angle.sin())*Id
  D1=(val+VP@valh@VQ)/(2*scal(op+oq))
  z=-(DP@D1@IQ)
  z2=z.take(lambda a:a[:,2]);z3=z.take(lambda a:a[:,3])
  d0=d0+z2*(-vg[:,nu]*cN/6)
  d1=d1+(z2*(cN*cM)-z3*(cN*cN)+sN*z3*cN-sN*z2*cM)*(vg[:,nu]/6)
 return np.array([-1j*d0.a[1],-d1.a[3]])
def ev(N):
 s=np.zeros(2,complex)
 ii=np.arange(1,N**4)
 for off in range(0,len(ii),2048):
  j=ii[off:off+2048];ix=np.stack([(j//N**a)%N for a in range(4)],axis=1)
  k=2*np.pi*np.where(ix<=N//2,ix,ix-N)/N
  s+=FF(k,np.pi/N*np.ones(4)).sum(1)
 return s/N**4
for N in map(int,sys.argv[1:]):print('jet',N,ev(N),sum(ev(N)),flush=True)
