"""Exact integer-ball enclosure of the finite original flat-Wilson axial
quadratic helical coefficient; no floating point operations in enclosure."""
import numpy as np, math, sys
S=1<<80
def ceildiv(a,b): return -((-a)//b)
def mid(lo,hi):
    c=(lo+hi)//2; return R(c,max(c-lo,hi-c))
class R:
    def __init__(self,c,e=0): self.c=int(c);self.e=int(e)
    @staticmethod
    def int(n): return R(n*S)
    def __neg__(self): return R(-self.c,self.e)
    def __add__(self,b):
        if isinstance(b,int): b=R.int(b)
        return R(self.c+b.c,self.e+b.e)
    __radd__=__add__
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,int):return R(self.c*b,self.e*abs(b))
        ac,ae,bc,be=self.c,self.e,b.c,b.e
        return R(ac*bc//S,ceildiv(abs(ac)*be+abs(bc)*ae+ae*be,S)+1)
    __rmul__=__mul__
    def inv(self):
        lo,hi=self.c-self.e,self.c+self.e
        assert lo*hi>0,(lo,hi)
        return mid(S*S//hi,ceildiv(S*S,lo)) if lo>0 else mid(S*S//hi,ceildiv(S*S,lo))
    def __truediv__(self,b):
        if isinstance(b,int):b=R.int(b)
        return self*b.inv()
    def sqrt(self):
        lo,hi=self.c-self.e,self.c+self.e
        assert lo>=0
        return mid(math.isqrt(lo*S),math.isqrt(hi*S)+1)
    def result(self): return float(self.c-self.e)/S,float(self.c+self.e)/S
# matrices represented by fixed centers real+imag scaled and a uniform complex L1 radius
def zeros(): return np.zeros((4,4),dtype=object)
class M:
    def __init__(self,r,i=None,e=0):
        self.r=r; self.i=zeros() if i is None else i; self.e=int(e)
        self.mx=max(abs(int(a))+abs(int(b)) for a,b in zip(self.r.flat,self.i.flat))
    @staticmethod
    def exact(a):
        return M(np.array(a.real,dtype=object).astype(int).astype(object)*S,np.array(a.imag,dtype=object).astype(int).astype(object)*S)
    def __neg__(self):return M(-self.r,-self.i,self.e)
    def __add__(self,b):return M(self.r+b.r,self.i+b.i,self.e+b.e)
    def __sub__(self,b):return self+-b
    def __matmul__(self,b):
        rr=self.r@b.r-self.i@b.i;ii=self.r@b.i+self.i@b.r
        e=ceildiv(4*(self.mx*b.e+b.mx*self.e+self.e*b.e),S)+2
        return M(rr//S,ii//S,e)
    def sc(self,b):
        if isinstance(b,int):return M(self.r*b,self.i*b,self.e*abs(b))
        return M(self.r*b.c//S,self.i*b.c//S,ceildiv(self.mx*b.e+abs(b.c)*self.e+self.e*b.e,S)+2)
    def timesi(self):return M(-self.i,self.r,self.e)
    def tr(self):
        return R(sum(int(v) for v in self.r.diagonal()),4*self.e),R(sum(int(v) for v in self.i.diagonal()),4*self.e)
I=M.exact(np.eye(4,dtype=complex));Z=M(zeros());s1=np.array([[0,1],[1,0]],complex);s2=np.array([[0,-1j],[1j,0]],complex);s3=np.diag([1,-1]);I2=np.eye(2)
g=[M.exact(np.kron(s1,s1)),M.exact(np.kron(s1,s2)),M.exact(np.kron(s1,s3)),M.exact(np.kron(s2,I2))]
C=g[0]@g[1]@g[2]@g[3];F=g[3]@C
n=6; shift=1
rt=R.int(3).sqrt()/2;half=R.int(1)/2
si=[half,R.int(1),half,-half,R.int(-1),-half];co=[rt,R.int(0),-rt,-rt,R.int(0),rt]
signs=[1,-1]
f1cache={};f2cache={}
def f1(w,v,s,t):
    if s==t:return R.int(0)
    key=(w.c,w.e,v.c,v.e)
    # sign divided difference 2/(w+v), independent ordering
    if key not in f1cache:f1cache[key]=R.int(2)/(w+v)
    return f1cache[key]
def f2(w,v,u,s,t,r):
    if s==t==r:return R.int(0)
    key=(w.c,w.e,v.c,v.e,u.c,u.e,s,t,r)
    if key not in f2cache:
        pp=[x for x,b in zip((w,v,u),(s,t,r)) if b>0];nn=[x for x,b in zip((w,v,u),(s,t,r)) if b<0]
        if len(pp)==2:f2cache[key]=R.int(-2)/((pp[0]+nn[0])*(pp[1]+nn[0]))
        else:f2cache[key]=R.int(2)/((pp[0]+nn[0])*(pp[0]+nn[1]))
    return f2cache[key]
def flat(idx):
    k=R.int(-1)+sum((R.int(1)-co[j] for j in idx),R.int(0))
    sl=Z
    for i,j in enumerate(idx):sl=sl+g[i].sc(si[j])
    X=I.sc(k)+sl.timesi()
    w=(k*k+sum((si[j]*si[j] for j in idx),R.int(0))).sqrt()
    W=(C@X).sc(w.inv())
    P=[(I+W.sc(s)).sc(half) for s in signs]
    K=I-sl.timesi().sc((w+k).inv())
    return w,P,K
dat0={(i,j,k,l):flat((i,j,k,l)) for i in range(n) for j in range(n) for k in range(n) for l in range(n)}
res=R.int(0);im=R.int(0)
for p1 in range(n):
 for p2 in range(n):
  for p4 in range(n):
   dat=[dat0[p1,p2,p3,p4] for p3 in range(n)]
   B1=C@(I.sc(si[p1])+g[0].timesi().sc(co[p1]));B2=C@(I.sc(si[p2])+g[1].timesi().sc(co[p2]))
   Bd={1:(B1-B2.timesi()).sc(half),-1:(B1+B2.timesi()).sc(half)}
   Bdd=C@I.sc((co[p1]+co[p2])*half)- (C@(g[0].sc(si[p1])+g[1].sc(si[p2])).timesi()).sc(half)
   for j in range(n):
    w,P,K=dat[j];d2=Z;term=Z
    for i,s in enumerate(signs):
     for h,t in enumerate(signs):
      if s!=t:d2=d2+(P[i]@Bdd@P[h]).sc(f1(w,w,s,t))
    for sg in signs:
     k=(j-sg*shift)%n;v,Q,L=dat[k];B=Bd[sg];Bc=Bd[-sg];d=Z;dc=Z
     for i,s in enumerate(signs):
      for h,t in enumerate(signs):
       dd=f1(w,v,s,t)
       if s!=t:
        d=d+(P[i]@B@Q[h]).sc(dd);dc=dc+(Q[h]@Bc@P[i]).sc(dd)
       for r,u in enumerate(signs):
        if not s==t==u:d2=d2+(P[i]@B@Q[h]@Bc@P[r]).sc(2*f2(w,v,w,s,t,u))
     d=(C@d).sc(half);dc=(C@dc).sc(half)
     term=term+(K@d@L@dc@K).sc(2)
    d2=(C@d2).sc(half)
    z,wz=(F@(term-K@d2@K)).tr();res=res+z;im=im+wz
res=res/(n**4);im=im/(n**4)
assert 0<res.c-res.e
assert 46*S//1000 < res.c-res.e < res.c+res.e < 47*S//1000
print('n=6; exact fixed-point scale',S)
print('real center numerator',res.c,'error numerator',res.e)
print('imag center numerator',im.c,'error numerator',im.e)
print('real approx bounds',res.result(),'imag approx bounds',im.result())
print('PASS exact real interval lies in (46/1000,47/1000)')
