import numpy as np,itertools as it,math
from sympy import QQ_I
from fractions import Fraction
from sympy.polys.rings import ring
RR,z0,z1,z2,z3,W,T,B,A=ring('z0,z1,z2,z3,W,T,B,A',QQ_I);zs=[z0,z1,z2,z3]
def mono(e):return RR.from_dict({tuple(e):QQ_I.one})
zmin=[mono([-1 if j==i else 0 for j in range(8)])for i in range(4)]
Wmin=mono([0,0,0,0,-1,0,0,0]);Tmin=mono([0,0,0,0,0,-1,0,0]);Bmin=mono([0,0,0,0,0,0,-1,0]);Amin=mono([0,0,0,0,0,0,0,-1])
ip=QQ_I(0,1);hp=QQ_I(Fraction(1,2),0)
d={'w':W}
for i in range(4):
 d['s'+str(i)]=(zs[i]*zs[i]-zmin[i]*zmin[i])/(2*ip)
 d['c'+str(i)]=(zs[i]*zs[i]+zmin[i]*zmin[i])*hp
 d['sh'+str(i)]=(zs[i]-zmin[i])/(2*ip)
 d['ch'+str(i)]=(zs[i]+zmin[i])*hp
a_poly=4*sum(d['sh'+str(i)]**2 for i in range(4));m_poly=3-sum(d['c'+str(i)]for i in range(4));b_poly=W+m_poly
den_lookup={}
for powers in it.product(range(4),repeat=4):
 if sum(powers)>3:continue
 pol=math.prod(x**n for x,n in zip([W,1+W,b_poly,a_poly],powers));iv=math.prod(x**n for x,n in zip([Wmin,Tmin,Bmin,Amin],powers))
 coef=pol[max(pol)]
 den_lookup[tuple(sorted((pol/coef).items()))]=iv*coef
def polynomial(out):
 live=reachable(out);ref={i:0 for i in live};val={};maxterms=0
 for i in live:
  n=nodes[i]
  if n[0] in ['a','m','v']:
   for j in n[1:]:ref[j]+=1
 for ind,i in enumerate(live):
  n=nodes[i];op=n[0]
  if op=='c':v=RR(n[1])
  elif op=='i':v=d[n[1]]
  elif op=='a':v=val[n[1]]+val[n[2]]
  elif op=='m':v=val[n[1]]*val[n[2]]
  else:
   q=val[n[1]]
   if len(q)==1 and next(iter(q))==(0,)*8:v=RR(1/next(iter(q.values())))
   else:
    qcoef=q[max(q)];normalized=q/qcoef
    v=den_lookup.get(tuple(sorted(normalized.items())))
    if v is None:print('unexpected inverse',q);raise RuntimeError
    v=v/qcoef
  val[i]=v;maxterms=max(maxterms,len(v))
  if op in ['a','m','v']:
   for j in n[1:]:
    ref[j]-=1
    if ref[j]==0:del val[j]
  if ind%1000==0:print('POLY',ind,len(live),'maxterms',maxterms,'live',len(val),flush=True)
 print('finalterms',len(val[out.i]),'maxterms',maxterms,flush=True)
 return val[out.i]
def symmetrize_poly(v):
 # Average over sign flips and all coordinate permutations, real part only.
 # Group Laurent exponents by sorted absolute tuple. Each orbit weight equal; coefficients real part.
 from collections import defaultdict
 out=defaultdict(lambda:QQ_I.zero)
 for exp,co in v.items():
  key=tuple(sorted(abs(x)for x in exp[:4]))+exp[4:]
  out[key]+=QQ_I(co.x,0)
 # sym orbit expansion to cos terms: signed invariance and period even exponents; all even.
 for key in out:
  if out[key]!=QQ_I.zero and any(n%2 for n in key[:4]):print('odd exponents',key,out[key]);raise RuntimeError
 # sum of exp orbit / #orbit = average over coordinate permutations of product cos(nθ)
 # where z=e^{ik/2}, exponent even n=2m -> Chebyshev T_m(cos k).
 from sympy.polys.rings import ring as rr
 RR2,c0,c1,c2,c3,w2,t2,b2,a2=rr('c0,c1,c2,c3,w,t,b,a',QQ_I);cs=[c0,c1,c2,c3]
 def power_var(i,e):return RR2.from_dict({tuple(e if j==i else 0 for j in range(8)):QQ_I.one})
 def cheb(x,n):
  if n==0:return RR2.one
  if n==1:return x
  y,z=RR2.one,x
  for j in range(2,n+1):y,z=z,2*x*z-y
  return z
 vv=RR2.zero;cache_sym={}
 for key,co in out.items():
  if co==QQ_I.zero:continue
  if key[:4] in cache_sym:sub,sz=cache_sym[key[:4]]
  else:
   ps=set(it.permutations(key[:4]));sub=RR2.zero
   for p in ps:
    a=RR2.one
    for j,n in enumerate(p):a*=cheb(cs[j],n//2)
    sub+=a
   sz=len(ps);cache_sym[key[:4]]=(sub,sz)
  mulp=RR2.from_dict({(0,0,0,0)+key[4:]:co/sz})
  vv+=sub*mulp
 print('sym cos terms',len(vv),flush=True)
 return vv

def compress_poly(v,label):
 import json,gzip,base64
 data=[[list(k),str(c.x),str(c.y)]for k,c in v.items()]
 x=base64.b64encode(gzip.compress(json.dumps(data,separators=(',',':')).encode())).decode()
 print(label,len(data),len(x),x,flush=True)
def elementary_reduce(v):
 # v: symmetric polynomial in four cosines, Laurent denominator exponents.
 # group all denominator exponent tuples and reduce each symmetric block exactly.
 from collections import defaultdict
 R4,c0,c1,c2,c3=ring('c0,c1,c2,c3',QQ_I);cc=[c0,c1,c2,c3]
 Es=[sum(math.prod(s)for s in it.combinations(cc,j))for j in range(1,5)]
 R8,x1,x2,x3,x4,w,t,b,a=ring('x1,x2,x3,x4,w,t,b,a',QQ_I)
 groups=defaultdict(dict)
 for ex,co in v.items():groups[ex[4:]][ex[:4]]=co
 out=R8.zero;pcache={}
 for idx,(de,co) in enumerate(groups.items()):
  pp=R4.from_dict(co)
  while pp:
   ex=max(pp);coef=pp[ex]
   assert tuple(sorted(ex,reverse=True))==ex,('nonsymmetric',ex)
   e=tuple(ex[j]-(ex[j+1] if j<3 else 0)for j in range(4))
   if e not in pcache:pcache[e]=math.prod(z**n for z,n in zip(Es,e))
   pp-=pcache[e]*coef
   out+=R8.from_dict({e+de:coef})
 print('elementary cos terms',len(out),flush=True)
 return out

def normalize(v):
 # Substitute elementary cosines in terms of A=Σhat², E2=2(w²−1), E3,E4.
 R4,A,e3,e4,w=ring('A,e3,e4,w',QQ_I)
 e2=2*(w*w-1)
 Es=[4-A/2,6-3*A/2+e2/4,4-3*A/2+e2/2-e3/8,1-A/2+e2/4-e3/8+e4/16]
 # common denom target W,T,B,A.
 mins=[min([0]+[e[j]for e in v])for j in range(4,8)];dw,dt,db,da=[-m for m in mins]
 fac=[w,w+1,w-1+A/2,A]
 num=R4.zero;cache={}
 for ex,c0 in v.items():
  if ex[:4] not in cache:cache[ex[:4]]=math.prod(z**n for z,n in zip(Es,ex[:4]))
  term=cache[ex[:4]]*c0
  for z,m,d in zip(fac,ex[4:],[dw,dt,db,da]):term*=z**(m+d)
  num+=term
 # cancel exact polynomial factors W,T,B,A if possible.
 den=[dw,dt,db,da]
 for j,z in enumerate(fac):
  while den[j]>0:
   q,r=divmod(num,z)
   if r:break
   num=q;den[j]-=1
 print('NUM den W,T,B,A',den,'terms',len(num),'poly',num,flush=True)
 print('NORMALIZED_TABLE',den,[(list(e),str(c0.x))for e,c0 in sorted(num.items())if c0],flush=True)
 return num,den


# exact four-Clifford scalar pure gauge centered deletion derivative
def cv(t):
 t=complex(t);return QQ_I(Fraction(t.real).limit_denominator(12),Fraction(t.imag).limit_denominator(12))
def ar(x):return np.vectorize(lambda t:RR(cv(t)),otypes=[object])(x)
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4,dtype=complex)
G=np.array([np.block([[z,-1j*t],[1j*t,z]])for t in sig]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);ep=np.array([[0,1],[-1,0.]])
C=np.block([[-ep,z],[z,ep]]);Ci=np.linalg.inv(C);up=np.linalg.inv(ep)
planes=list(it.combinations(range(4),2)); Fspin=np.array([(G[a]@G[b]@Ci)[:2,:2]for a,b in planes])
G=ar(G);ch=ar(ch);C=ar(C);Ci=ar(Ci);I=ar(I);Fspin=ar(Fspin)
sn=[d['s'+str(i)]for i in range(4)];co=[d['c'+str(i)]for i in range(4)];shh=[d['sh'+str(i)]for i in range(4)];chh=[d['ch'+str(i)]for i in range(4)]
def sc(x,a):return np.vectorize(lambda v:v*a,otypes=[object])(x)
b=3-sum(co);gs=sum((sc(G[i],sn[i])for i in range(4)))
gmin=[sc(G[i],chh[i])-sc(I,ip*shh[i])for i in range(4)];gplus=[sc(G[i],chh[i])+sc(I,ip*shh[i])for i in range(4)]
dmin=[C@sc(gmin[i]+sc(ch@gmin[i]@ch@(sc(I,b)+sc(gs,ip)),Wmin),Tmin/2)for i in range(4)]
dplus=[C@sc(gplus[i]+sc(ch@gplus[i]@ch@(sc(I,b)-sc(gs,ip)),Wmin),Tmin/2)for i in range(4)]
SS=-(I-sc(gs,ip*Bmin))@Ci
ff=[sum((sc(Fspin[m],ip*chh[a]*chh[b0]*(2*shh[a]*int(mu==b0)-2*shh[b0]*int(mu==a)))for m,(a,b0) in enumerate(planes)))for mu in range(4)]
dd=sn[3]*(W*W-b*(b+co[3]))*Wmin**3/2
out1=RR.zero;out2=RR.zero
for mu,nu in it.product(range(4),repeat=2):
 BB=dd*sum(int(up[a,b0])*ff[nu][b0,0]*ff[mu][a,0]for a,b0 in it.product(range(2),repeat=2))/24
 if not BB:continue
 tr0=dmin[nu][0]@SS@dplus[mu][2];tr1=dmin[nu][2]@SS@dplus[mu][0]
 out1+=BB*(-tr0+tr1)
 D2=sc(-(C@(gmin[nu]@(sc(I,b)-sc(gs,ip))@gmin[mu]+gplus[mu]@(sc(I,b)+sc(gs,ip))@gplus[nu])),Wmin*Tmin/2)
 out2+=-BB*(D2[0,2]-D2[2,0])/2
out=(out1+out2)*Amin**2*(2/ip)
print('rawterms',len(out),flush=True)
vv=symmetrize_poly(out);ee=elementary_reduce(vv);num,den=normalize(ee)

# Exact infrared separation, S=1/(24A). W-1=A^2 b/(2T); Q=B/A.
from sympy.polys.rings import ring
Ra,A3,E3,E4,w3,u3=ring('a,e3,e4,w,u',QQ_I)
p=Ra.from_dict({e+(0,):v for e,v in num.items()})
p-=w3**3*(w3+1)**2*(w3-1+A3/2)*A3/24
# replace w by 1+u; then e3=A^3*c, e4=A^4*d, u=A^2*b/(2T).
po=Ra.zero
for e,c0 in p.items():
 a,c,d,w,u=e
 po+=c0*A3**a*E3**c*E4**d*(1+u3)**w*u3**u
terms={}
for e,c0 in po.items():
 a,c,d,w,u=e;assert w==0
 aa=a+3*c+4*d+2*u-3
 assert aa>=0,(e,c0)
 ex=(aa,u,c,d,-3,-2-u,-1)
 terms[ex]=terms.get(ex,QQ_I.zero)+c0/2**u
print('RESIDUAL_ANGULAR',[(list(e),str(c0.x))for e,c0 in sorted(terms.items())if c0],flush=True)

expected=[[0,0,0,0,-3,-2,-1,"-1/48"],[0,1,0,0,-3,-3,-1,"7/36"],[1,0,0,0,-3,-2,-1,"-1/192"],[1,0,1,0,-3,-2,-1,"5/192"],[1,1,0,0,-3,-3,-1,"-23/144"],[1,2,0,0,-3,-4,-1,"1/12"],[2,0,0,0,-3,-2,-1,"1/768"],[2,0,0,1,-3,-2,-1,"1/576"],[2,0,1,0,-3,-2,-1,"-37/2304"],[2,1,0,0,-3,-3,-1,"-11/288"],[2,1,1,0,-3,-3,-1,"-1/192"],[2,2,0,0,-3,-4,-1,"13/144"],[3,0,1,0,-3,-2,-1,"-5/3072"],[3,0,2,0,-3,-2,-1,"-1/512"],[3,1,0,0,-3,-3,-1,"5/2304"],[3,1,0,1,-3,-3,-1,"1/192"],[3,1,1,0,-3,-3,-1,"1/384"],[3,2,0,0,-3,-4,-1,"-5/32"],[3,3,0,0,-3,-5,-1,"13/144"],[4,0,0,1,-3,-2,-1,"-1/9216"],[4,0,1,0,-3,-2,-1,"37/36864"],[4,0,1,1,-3,-2,-1,"1/1536"],[4,0,2,0,-3,-2,-1,"1/3072"],[4,1,0,0,-3,-3,-1,"1/1536"],[4,1,0,1,-3,-3,-1,"1/768"],[4,1,1,0,-3,-3,-1,"-7/1024"],[4,2,0,0,-3,-4,-1,"-37/2304"],[4,2,1,0,-3,-4,-1,"-1/128"],[4,3,0,0,-3,-5,-1,"-1/64"],[5,0,1,1,-3,-2,-1,"-1/6144"],[5,0,2,0,-3,-2,-1,"7/24576"],[5,1,0,1,-3,-3,-1,"-1/2304"],[5,1,1,0,-3,-3,-1,"17/18432"],[5,1,2,0,-3,-3,-1,"-1/2048"],[5,2,0,0,-3,-4,-1,"1/1536"],[5,2,0,1,-3,-4,-1,"5/1152"],[5,2,1,0,-3,-4,-1,"-31/9216"],[5,3,0,0,-3,-5,-1,"-139/2304"],[5,4,0,0,-3,-6,-1,"25/576"],[6,0,1,1,-3,-2,-1,"-1/12288"],[6,0,2,0,-3,-2,-1,"1/49152"],[6,1,0,1,-3,-3,-1,"-1/18432"],[6,1,1,0,-3,-3,-1,"1/73728"],[6,1,1,1,-3,-3,-1,"1/6144"],[6,1,2,0,-3,-3,-1,"5/24576"],[6,2,0,0,-3,-4,-1,"1/6144"],[6,2,0,1,-3,-4,-1,"5/9216"],[6,2,1,0,-3,-4,-1,"-5/9216"],[6,3,0,0,-3,-5,-1,"-5/1152"],[6,3,1,0,-3,-5,-1,"-13/3072"],[6,4,0,0,-3,-6,-1,"-41/2304"],[7,1,1,1,-3,-3,-1,"-1/12288"],[7,1,2,0,-3,-3,-1,"1/49152"],[7,2,0,1,-3,-4,-1,"-5/36864"],[7,2,1,0,-3,-4,-1,"-1/147456"],[7,3,0,0,-3,-5,-1,"1/18432"],[7,3,0,1,-3,-5,-1,"5/3072"],[7,3,1,0,-3,-5,-1,"-7/6144"],[7,4,0,0,-3,-6,-1,"-103/9216"],[7,5,0,0,-3,-7,-1,"3/256"],[8,2,0,1,-3,-4,-1,"-1/73728"],[8,2,1,0,-3,-4,-1,"1/294912"],[8,3,0,1,-3,-5,-1,"7/36864"],[8,3,1,0,-3,-5,-1,"-13/147456"],[8,4,0,0,-3,-6,-1,"-7/12288"],[8,4,1,0,-3,-6,-1,"-1/1024"],[8,5,0,0,-3,-7,-1,"-17/4608"],[9,3,0,1,-3,-5,-1,"-1/73728"],[9,3,1,0,-3,-5,-1,"1/294912"],[9,4,0,0,-3,-6,-1,"-1/73728"],[9,4,0,1,-3,-6,-1,"1/3072"],[9,4,1,0,-3,-6,-1,"-1/6144"],[9,5,0,0,-3,-7,-1,"-3/4096"],[9,6,0,0,-3,-8,-1,"1/576"],[10,4,0,1,-3,-6,-1,"1/36864"],[10,4,1,0,-3,-6,-1,"-1/147456"],[10,5,0,0,-3,-7,-1,"-1/73728"],[10,5,1,0,-3,-7,-1,"-1/12288"],[10,6,0,0,-3,-8,-1,"-1/9216"],[11,5,0,1,-3,-7,-1,"1/36864"],[11,5,1,0,-3,-7,-1,"-1/147456"],[11,6,0,0,-3,-8,-1,"1/36864"],[11,7,0,0,-3,-9,-1,"1/9216"],[12,7,0,0,-3,-9,-1,"1/36864"]]
assert [[*e,str(c.x)]for e,c in sorted(terms.items())if c]==expected
assert den==[3,2,1,2]
assert all(c.y==0 for c in num.values()) and all(c.y==0 for c in terms.values())
print('EXACT TABLE PASS')
