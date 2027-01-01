import numpy as np, sympy as sy,itertools as it,math,time,collections
from fractions import Fraction
POLY={"P":[[[6,1,0,0],"-2/3"],[[6,0,1,0],"14/3"],[[6,0,0,1],"7"],[[6,0,0,0],"2"],[[5,2,0,0],"2/3"],[[5,1,1,0],"29/3"],[[5,1,0,1],"36"],[[5,1,0,0],"185/6"],[[5,0,1,0],"-67/3"],[[5,0,0,1],"103/12"],[[5,0,0,0],"8"],[[4,3,0,0],"31/2"],[[4,2,1,0],"-5/3"],[[4,2,0,0],"-323/4"],[[4,1,1,0],"-1471/12"],[[4,1,0,1],"-139/3"],[[4,1,0,0],"-204"],[[4,0,1,0],"-43"],[[4,0,0,1],"-211/6"],[[4,0,0,0],"-56"],[[3,4,0,0],"-13/3"],[[3,3,0,0],"-38/3"],[[3,2,1,0],"313/2"],[[3,2,0,1],"-148/3"],[[3,2,0,0],"-1247/6"],[[3,1,2,0],"-12"],[[3,1,1,0],"1943/12"],[[3,1,0,1],"-107/3"],[[3,1,0,0],"93"],[[3,0,2,0],"-117/4"],[[3,0,1,1],"42"],[[3,0,1,0],"443/3"],[[3,0,0,1],"12"],[[3,0,0,0],"44"],[[2,4,0,0],"374/3"],[[2,3,1,0],"-110/3"],[[2,3,0,0],"703/6"],[[2,2,1,0],"-1703/3"],[[2,2,0,1],"-326/3"],[[2,2,0,0],"2159/3"],[[2,1,2,0],"-140"],[[2,1,1,1],"240"],[[2,1,1,0],"1045/6"],[[2,1,0,1],"-242"],[[2,1,0,0],"308"],[[2,0,2,0],"-58"],[[2,0,1,1],"96"],[[2,0,1,0],"319/3"],[[2,0,0,1],"-392/3"],[[1,5,0,0],"-62/3"],[[1,4,0,0],"623/3"],[[1,3,1,0],"-178"],[[1,3,0,1],"-836/3"],[[1,3,0,0],"384"],[[1,2,2,0],"46"],[[1,2,1,0],"1345/6"],[[1,2,0,1],"-1213/3"],[[1,2,0,0],"496/3"],[[1,1,2,0],"-103/2"],[[1,1,1,1],"134"],[[1,1,1,0],"325/3"],[[1,1,0,1],"-776/3"],[[1,1,0,0],"-160/3"],[[1,0,2,0],"-8"],[[1,0,1,1],"22"],[[1,0,1,0],"-32"],[[1,0,0,1],"-16/3"],[[0,5,0,0],"-224/3"],[[0,4,1,0],"28"],[[0,4,0,0],"-1240/3"],[[0,3,1,0],"-404/3"],[[0,3,0,1],"176/3"],[[0,3,0,0],"-104"],[[0,2,2,0],"-144"],[[0,2,1,1],"320"],[[0,2,1,0],"170/3"],[[0,2,0,1],"-56"],[[0,2,0,0],"-32"],[[0,1,2,0],"12"],[[0,1,1,1],"122"],[[0,1,1,0],"16"],[[0,1,0,1],"16/3"],[[0,0,2,0],"24"],[[0,0,1,1],"8"]],"Q":[[[6,1,0,0],"-1"],[[6,0,1,0],"3"],[[6,0,0,1],"9/2"],[[6,0,0,0],"1"],[[5,2,0,0],"-7/6"],[[5,1,1,0],"1/6"],[[5,1,0,0],"14"],[[5,0,1,0],"-65/4"],[[5,0,0,1],"-11/4"],[[5,0,0,0],"4"],[[4,3,0,0],"-1/6"],[[4,2,0,0],"-149/6"],[[4,1,1,0],"307/12"],[[4,1,0,1],"112/3"],[[4,1,0,0],"-181/2"],[[4,0,1,0],"23/2"],[[4,0,0,1],"5/2"],[[4,0,0,0],"-28"],[[3,3,0,0],"147/2"],[[3,2,1,0],"-28/3"],[[3,2,0,0],"-395/6"],[[3,1,1,0],"-3551/12"],[[3,1,0,1],"-86"],[[3,1,0,0],"239/6"],[[3,0,2,0],"-63/4"],[[3,0,1,1],"27"],[[3,0,1,0],"-95/2"],[[3,0,0,1],"-41/2"],[[3,0,0,0],"22"],[[2,4,0,0],"-13"],[[2,3,0,0],"103/2"],[[2,2,1,0],"361/3"],[[2,2,0,1],"-172"],[[2,2,0,0],"895/3"],[[2,1,2,0],"-8"],[[2,1,1,0],"4345/6"],[[2,1,0,1],"-99"],[[2,1,0,0],"484/3"],[[2,0,2,0],"-7"],[[2,0,1,1],"6"],[[2,0,1,0],"1511/6"],[[2,0,0,1],"-55"],[[1,4,0,0],"-52/3"],[[1,3,1,0],"-52/3"],[[1,3,0,0],"-989/3"],[[1,2,1,0],"-1165/3"],[[1,2,0,1],"457/3"],[[1,2,0,0],"-184/3"],[[1,1,2,0],"-441/2"],[[1,1,1,1],"338"],[[1,1,1,0],"-1193/3"],[[1,1,0,1],"-142/3"],[[1,1,0,0],"-128/3"],[[1,0,2,0],"-147/2"],[[1,0,1,1],"109"],[[1,0,1,0],"-132"],[[1,0,0,1],"8/3"],[[0,4,0,0],"328/3"],[[0,3,1,0],"-368/3"],[[0,3,0,1],"-208/3"],[[0,3,0,0],"1120/3"],[[0,2,2,0],"54"],[[0,2,1,0],"281/3"],[[0,2,0,1],"-184"],[[0,2,0,0],"256/3"],[[0,1,2,0],"207"],[[0,1,1,1],"-198"],[[0,1,1,0],"28"],[[0,1,0,1],"-80/3"],[[0,0,2,0],"72"],[[0,0,1,1],"-72"]],"Q0":"0"}
# exact polynomial coefficients expanded in individual nonnegative d_i
xx=sy.symbols('x0:4');e=[sum(sy.prod(xx[i]for i in I)for I in it.combinations(range(4),j))for j in range(1,5)]
def mk(terms):
 return sy.Poly(sy.expand(sum(sy.Rational(c)*sy.prod(e[i]**m[i]for i in range(4))for m,c in terms)),*xx)
P=mk(POLY['P']);Q=mk(POLY['Q'])
def coeff(p):
 terms=p.terms();deg=max(max(m)for m,c in terms);D=math.lcm(*(int(c.q)for m,c in terms))
 C=np.zeros((deg+1,)*4,float);R=np.zeros_like(C)
 for m,c in terms:
  f=float(c);C[m]=f
  # exact rational enclosed by adjacent doubles
  R[m]=max(np.nextafter(f,np.inf)-f,f-np.nextafter(f,-np.inf))
 print('coeff',len(terms),deg,D,max(abs(int(c*D))for m,c in terms),flush=True)
 return C,R
PP=[coeff(p)for p in [P,Q,P*P,Q*Q]]
# fixed point exact rational interval on 2^-384 grid, rigorous Machin+sin Taylor
S=1<<384
def cdiv(a,b):return -((-a)//b)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[1],-x[0])
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 z=[a*b for a in x for b in y]
 return (min(z)//S,cdiv(max(z),S))
def div(x,y):
 assert y[0]>0
 q=[(a*S,b)for a in x for b in y]
 return(min(a//b for a,b in q),max(cdiv(a,b)for a,b in q))
def mr(x,n,d=1):
 assert d>0
 return ((x[0]*n)//d,cdiv(x[1]*n,d))if n>=0 else neg(mr(x,-n,d))
def rational(x):return (x.numerator*S//x.denominator,cdiv(x.numerator*S,x.denominator))
def arctan(q,n=100):
 s=sum(Fraction((-1)**j,q**(2*j+1)*(2*j+1))for j in range(n));r=Fraction(1,q**(2*n+1)*(2*n+1))
 return rational(s)[0],rational(s+r)[1]
PI=sub(mr(arctan(5),16),mr(arctan(239),4))
assert PI[0]>0
def sinq(a,N):
 # sin(πa/N) exact range reduction to [0,π/2], high precision alternating Taylor
 a=a%(2*N);sg=1
 if a>N:a=2*N-a;sg=-1
 if 2*a>N:a=N-a
 if a==0:return (0,0)
 x=mr(PI,a,N);x2=mul(x,x);term=x;z=term
 for j in range(1,100):
  term=mr(mul(term,x2),-1,(2*j)*(2*j+1));z=add(z,term)
 # alternating next-term absolute bound; rounding in recurrence included (even if interval contains zero)
 rem=mr(mul(term,x2),-1,200*201);rr=max(abs(rem[0]),abs(rem[1]));z=(z[0]-rr,z[1]+rr)
 return z if sg==1 else neg(z)
def tofloat(x):
 a=float(Fraction(x[0],S));b=float(Fraction(x[1],S))
 return np.nextafter(a,-np.inf),np.nextafter(b,np.inf)
def moments(N,deg):
 sin=[sinq(a,N)for a in range(2*N)];ends=[sub((S,S),sinq(N+2*a,2*N))for a in range(N+1)]
 # cos(k)=sin(pi/2+k), formula N+2a over 2N
 DL=[];DU=[]
 for x in ends:
  a,b=tofloat(x);DL.append(max(a,0));DU.append(min(b,2.))
 LM=np.zeros((N,deg+1));HM=LM.copy()
 for a in range(N):
  for n in range(deg+1):
   z=rational(Fraction(math.comb(2*n,n),N*2**n))
   for m in range(1,n+1):
    t=sub(sin[(m*(a+1))%(2*N)],sin[(m*a)%(2*N)])
    t=div(t,mr(PI,m));t=mr(t,2*(-1)**m*math.comb(2*n,n+m),2**n);z=add(z,t)
   l,h=tofloat(z);LM[a,n]=max(l,0);HM[a,n]=h
 C=(LM+HM)/2;R=np.nextafter(np.maximum(C-LM,HM-C),np.inf)
 return C,R,np.array(DL),np.array(DU)
# outward center/radius matrix multiply: K<=15, standard double gamma<2^-44; use >=2^-38
EPS=2**-38
def contract(a,r,m,s,axis):
 a=np.moveaxis(a,axis,-1);r=np.moveaxis(r,axis,-1)
 z=a@m.T
 rr=(abs(a)@s.T+r@abs(m).T+r@s.T+EPS*(abs(a)@abs(m).T))*(1+EPS)
 rr=np.nextafter(rr,np.inf)
 return np.moveaxis(z,-1,axis),np.moveaxis(rr,-1,axis)
def poly_boxes(M,R,indices,C,r):
 n=C.shape[0];m=M[:,:n];s=R[:,:n]
 for i in range(3):C,r=contract(C,r,m,s,i)
 ll=[];hh=[]
 for j in range(0,len(indices),250000):
  a,b,c,d=indices[j:j+250000].T;v=C[a,b,c];rr=r[a,b,c]
  z=np.einsum('bi,bi->b',v,m[d]);rad=(np.einsum('bi,bi->b',abs(v),s[d])+np.einsum('bi,bi->b',rr,abs(m[d]))+np.einsum('bi,bi->b',rr,s[d])+EPS*np.einsum('bi,bi->b',abs(v),abs(m[d])))*(1+EPS)
  ll.append(np.nextafter(z-rad,-np.inf));hh.append(np.nextafter(z+rad,np.inf))
 return np.concatenate(ll),np.concatenate(hh)
# simple positive denominator outward endpoint bounds
def up(x):return np.nextafter(x,np.inf)
def dn(x):return np.nextafter(x,-np.inf)
def sqrt_bounds(x):
 a=np.where(x==0,0,dn(np.sqrt(x)));b=np.where(x==0,0,up(np.sqrt(x)))
 for _ in range(3):a=np.where((x!=0)&(up(a*a)>x),dn(a),a);b=np.where((x!=0)&(dn(b*b)<x),up(b),b)
 assert np.all((x==0)|(up(a*a)<=x)) and np.all((x==0)|(dn(b*b)>=x))
 return a,b
def den_bounds(d,lo):
 # monotone input, choose direction for every op; sqrt verified
 f=dn if lo else up
 E=f(f(f(d[:,0]+d[:,1])+d[:,2])+d[:,3]);EE=np.zeros(len(d))
 for i,j in it.combinations(range(4),2):EE=f(EE+f(d[:,i]*d[:,j]))
 E=np.maximum(E,0);EE=np.maximum(EE,0)
 wl,wh=sqrt_bounds(f(1+f(2*EE)));om=wl if lo else wh
 # delta=2E2/(omega+1) use opposite omega bound
 de=f(f(2*EE)/(up(1+wh)if lo else dn(1+wl)))
 dd=f(E+de)
 # denominator product monotone powers
 y=f(2*E)
 for z,n in [(om,4),(f(om+1),3),(dd,3)]:
  for _ in range(n):y=f(y*z)
 return y,de
# interval product with exact range
def imul(a,b,c,d):
 x=np.stack([a*c,a*d,b*c,b*d]);return dn(x.min(0)),up(x.max(0))
def cert(N):
 M,R,DL,DU=moments(N,max(x[0].shape[0]-1 for x in PP))
 idx=np.array(list(it.combinations_with_replacement(range(N),4)),dtype=int);wt=[]
 for I0 in idx:
  m=math.factorial(4)
  for c in collections.Counter(I0).values():m//=math.factorial(c)
  wt.append(m)
 wt=np.array(wt)
 assert wt.sum()==N**4
 idx=idx[1:];wt=wt[1:]
 # volume each box 1/N^4 exactly if dyadic N
 V=1/N**4
 loP,hiP=poly_boxes(M,R,idx,*PP[0]);loQ,hiQ=poly_boxes(M,R,idx,*PP[1]);loP2,hiP2=poly_boxes(M,R,idx,*PP[2]);loQ2,hiQ2=poly_boxes(M,R,idx,*PP[3])
 d0=DL[idx];d1=DU[idx+1];L,delL=den_bounds(d0,True);H,delH=den_bounds(d1,False)
 R0lo=dn(1/H);R0hi=up(1/L);R1lo=dn(delL/H);R1hi=up(delH/L)
 # use exact interval-radius center and error; sqrt positive upper
 Lsum=0.;Hsum=0.;Etotal=0.;ABS=0.
 for lo,hi,sq,a,b in [(loP,hiP,hiP2,R0lo,R0hi),(loQ,hiQ,hiQ2,R1lo,R1hi)]:
  mid=(a+b)/2;rad=up(np.maximum(mid-a,b-mid));err=up(rad*sqrt_bounds(up(V*np.maximum(sq,0)))[1]);ll,hh=imul(lo,hi,mid,mid)
  Lsum+=np.dot(wt,dn(ll-err));Hsum+=np.dot(wt,up(hh+err));Etotal+=np.dot(wt,err);ABS+=np.dot(wt,np.maximum(abs(ll),abs(hh))+err)
 # origin Npoly positivity and upper bound using E1<=4dmax (exact rational bound dmax≤π²/(2N²))
 Emax=Fraction(20,N*N) # conservative 2π²<20
 Lead=Fraction(24);higher=Fraction(0);CM=Fraction(0)
 for m,c in POLY['P']:
  w=sum((i+1)*m[i]for i in range(4));coef=abs(Fraction(c))/math.prod(math.factorial(i+1)**m[i]for i in range(4));CM+=coef*Emax**(w-3)
  if w>3:higher+=coef*Emax**(w-3)
 for m,c in POLY['Q']:
  w=sum((i+1)*m[i]for i in range(4));coef=abs(Fraction(c))/math.prod(math.factorial(i+1)**m[i]for i in range(4));assert w>=1
  # delta<=E2<=E1²/2
  rr=coef*Emax**(w-1)/2;higher+=rr;CM+=rr
 assert higher<Lead, (N,float(higher))
 print('origin bound exact higher<24',float(higher),'CM',float(CM),flush=True)
 # origin H ≤CM/(16 E1), positive; upper normalized box integral ≤CM π²/(128N²)
 origin=up(up(up(float(CM))*10)/(128*N*N))
 # dot summation roundoff margin for up to N^4 terms, conservative 2^-20 relative absolute sum
 return Lsum-2**-20*(ABS+1),Hsum+origin+2**-20*(ABS+1),Etotal,origin,(Lsum+Hsum)/2, len(idx)
for N in [128]:
 t=time.time()
 try:print('Bernstein moment Cauchy',N,cert(N),'sec',time.time()-t,flush=True)
 except Exception as e:print('fail',N,e,flush=True)
