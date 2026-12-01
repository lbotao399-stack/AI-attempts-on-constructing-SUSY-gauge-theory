from fractions import Fraction as F
from itertools import product

def cosh(z): return (z+1/z)/2
def sinh(z): return (z-1/z)/2

ratios = list(map(F,["1","9/8","4/3","3/2","2","5","12","100"]))
pairs=0
for h in [2,6,8,12,20]:
    ss = [(sinh(z), sinh(z**h)/cosh(z**h), 1/cosh(z**h)) for z in ratios]
    for (f,s,y),(ff,ss_,yy) in product(ss,repeat=2):
        assert (y-yy)**2 <= h*(f-ff)*(s-ss_)
        pairs+=1
    for seed in range(1,17):
        ws=[F(1+(seed*(k+1)+k*k)%17) for k in range(len(ratios))]
        ave=lambda a: sum(w*v for w,v in zip(ws,a))/sum(ws)
        fs,ss_,ys=zip(*ss)
        a=ave(ys)
        b=ave([cosh(z**(h//2))/cosh(z**h) for z in ratios])
        q=(a*a+a)/2
        assert q>b*b
        var=ave([(y-a)**2 for y in ys])
        cov=ave([f*s for f,s in zip(fs,ss_)])-ave(fs)*ave(ss_)
        assert h*cov >= var
        left=4*a*q-var
        assert left<=0 or left*left <= 16*a*a*b*b*q
print(f'{pairs} exact two-gap comparisons and 80 three-lag variance/covariance bounds')

DOT=lambda x,y:sum(a*b for a,b in zip(x,y))
D=lambda x,y:x[0]*y[1]-x[1]*y[0]
for N in [36,48,60]:
  t,u=N//3,N//6
  for seed in range(1,8):
    # Complete auxiliary ordered positive transfer rows at both orientations.
    entries=[]
    for j,z in enumerate(ratios):
      for r in [1,-1] if z!=1 else [1]:
        E=[F(((1+i)*(seed+2)+3*j+r)%19-9,7) for i in range(4)]
        B=[F(((1+i)*(seed+3)+5*j+2*r)%23-11,11) for i in range(4)]
        X=[a+b for a,b in zip(E,B)]
        G=lambda chi:[(-1 if i>=2 else 1)*x for i,x in enumerate(chi)]
        entries.append((z**r,z, F(2+(j+seed)%7,100),E,X,G))
    def weight(v,R,a): return a*R**(t-v)
    def norms(v):
      return tuple(sum(weight(v,R,a)*DOT(C,C) for R,z,a,E,X,G in entries
                       for C in [item(E,X)]) for item in (lambda E,X:X,lambda E,X:E))
    a,b=tuple(map(max,zip(*(norms(v) for v in [u,N-u]))))
    def allrows(cut=None):
      c=[F(0),F(0)]; d=c.copy(); tau=c.copy()
      for R,z,k,E,X,G in entries:
        if cut is not None and z>cut: continue
        f=(1/R-R)/2
        c[0]+=k*DOT(G(X),X); c[1]+=k*DOT(X,X)
        d[0]+=k*f*DOT(X,X); d[1]+=k*f*DOT(G(X),X)
        tau[0]+=k*f*DOT(E,X); tau[1]+=k*f*DOT(G(E),X)
      return c,d,tau
    c,d,tau=allrows()
    for cut in ratios:
      C,d0,T=allrows(cut)
      z=cut**(-(t-u-1))
      for k in range(2):
        assert abs(c[k]-C[k]) <= 2*a*z
        assert abs(d[k]-d0[k]) <= a*z
        assert (tau[k]-T[k])**2 <= a*b*z*z
      dp,dd,dw=D(tau,d)-D(T,d0),D(c,tau)-D(C,T),D(c,d)-D(C,d0)
      assert dp*dp <= 16*a**3*b*z*z
      assert dd*dd <= 64*a**3*b*z*z
      assert abs(dw) <= 8*a*a*z
print('168 complete two-orientation, four-spin row and two-history cutoff checks')

# Rational bound on omitted hyperbolic terms at near-pole band edges.
from math import factorial
for k in [2,3,5,11,31,101]:
    l=F(1,k)
    for q in range(-8,9):
        x=l*q/8
        # Replace cosh(Λ) by its exact lower partial sum here, then add
        # rigorous geometric majorant on the omitted sinh tail.
        low_cosh=sum(l**(2*i)/factorial(2*i) for i in range(15))
        s=sum(abs(x)**(2*i+1)/factorial(2*i+1) for i in range(15))
        tail=F(2)*abs(x)**31/factorial(31)
        assert s-abs(x)+tail<=l*l*abs(x)*low_cosh/6
print('102 rigorous rational near-gap hyperbolic discretization envelopes')
