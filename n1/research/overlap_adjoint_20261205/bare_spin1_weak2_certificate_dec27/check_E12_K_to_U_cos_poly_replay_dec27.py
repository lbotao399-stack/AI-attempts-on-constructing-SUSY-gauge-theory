import numpy as np,itertools as it,math,sys,json,gzip,base64,hashlib,ast
from fractions import Fraction
from sympy import QQ_I
from sympy.polys.rings import ring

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
 # subtract S=−5/9 e2/A³ -> U−S = plus term.
 if den[3]<3:
  num*=A**(3-den[3]);den[3]=3
 num+=QQ_I(Fraction(5,9),0)*e2*A**(den[3]-3)*w**den[0]*(w+1)**den[1]*(w-1+A/2)**den[2]
 for j,z in enumerate(fac):
  while den[j]>0:
   q,r=divmod(num,z)
   if r:break
   num=q;den[j]-=1
 print('RES den W,T,B,A',den,'terms',len(num),'poly',num,flush=True)
 # shift w=1+u
 R4b,AA,EE3,EE4,u=ring('A,e3,e4,u',QQ_I);rr=R4b.zero
 for ex,coef in num.items():rr+=coef*AA**ex[0]*EE3**ex[1]*EE4**ex[2]*(1+u)**ex[3]
 print('RES shifted terms',len(rr),'poly',rr,flush=True)
 # normalized angular vars A,b=E2/A²,c=E3/A³,d=E4/A⁴,W,T,Q=(B/A)
 terms={}
 for e,coef in rr.items():
  a0,k,l,j=e;pa=a0+3*k+4*l+2*j-den[3]-den[2]
  if pa<0:print('negative angular A exponent',e,pa,coef,flush=True)
  assert pa>=0
  key=(pa,j,k,l,-den[0],-den[1]-j,-den[2])
  terms[key]=terms.get(key,QQ_I.zero)+coef/(2**j)
 print('ANG TERMS',[(list(key),str(c0.x))for key,c0 in sorted(terms.items())if c0],flush=True)
 return terms

if __name__=='__main__':
 data=base64.b64decode(open(sys.argv[1]).read())
 assert hashlib.sha256(data).hexdigest()=='852facbd9bcbddab3a23b337ae074036751eff17ab696bbbd0a4ee0c81464be2'
 rows=json.loads(gzip.decompress(data));R,*_=ring('c0,c1,c2,c3,w,t,b,a',QQ_I)
 v=R.from_dict({tuple(k):QQ_I(Fraction(re),Fraction(im))for k,re,im in rows})
 ee=elementary_reduce(v);t=normalize(ee)
 expected={tuple(e):QQ_I(Fraction(c),0)for e,c in ast.literal_eval("[([0, 0, 0, 0, -1, -3, -3], '-1/24'), ([0, 0, 1, 0, -1, -3, -3], '-1/2'), ([0, 1, 0, 0, -1, -4, -3], '5/36'), ([0, 2, 0, 0, -1, -5, -3], '32/9'), ([1, 0, 0, 1, -1, -3, -3], '-1/72'), ([1, 0, 1, 0, -1, -3, -3], '-1/144'), ([1, 1, 0, 0, -1, -4, -3], '1/36'), ([1, 2, 0, 0, -1, -5, -3], '17/36'), ([1, 3, 0, 0, -1, -6, -3], '10/3'), ([2, 0, 0, 1, -1, -3, -3], '-5/576'), ([2, 0, 1, 0, -1, -3, -3], '19/1152'), ([2, 0, 2, 0, -1, -3, -3], '3/64'), ([2, 1, 0, 0, -1, -4, -3], '-5/288'), ([2, 1, 0, 1, -1, -4, -3], '-1/72'), ([2, 1, 1, 0, -1, -4, -3], '-107/288'), ([2, 2, 0, 0, -1, -5, -3], '5/48'), ([2, 3, 0, 0, -1, -6, -3], '46/9'), ([2, 4, 0, 0, -1, -7, -3], '10/9'), ([3, 0, 0, 1, -1, -3, -3], '7/2304'), ([3, 0, 1, 0, -1, -3, -3], '1/1152'), ([3, 0, 2, 0, -1, -3, -3], '3/256'), ([3, 1, 0, 1, -1, -4, -3], '-13/576'), ([3, 1, 1, 0, -1, -4, -3], '-1/128'), ([3, 2, 0, 0, -1, -5, -3], '13/288'), ([3, 2, 1, 0, -1, -5, -3], '-1/96'), ([3, 3, 0, 0, -1, -6, -3], '25/72'), ([3, 4, 0, 0, -1, -7, -3], '5'), ([4, 0, 2, 0, -1, -3, -3], '1/1024'), ([4, 1, 1, 0, -1, -4, -3], '-1/256'), ([4, 1, 2, 0, -1, -4, -3], '7/256'), ([4, 2, 0, 0, -1, -5, -3], '1/144'), ([4, 2, 0, 1, -1, -5, -3], '-1/72'), ([4, 2, 1, 0, -1, -5, -3], '-17/144'), ([4, 3, 0, 0, -1, -6, -3], '1/18'), ([4, 4, 0, 0, -1, -7, -3], '26/9'), ([4, 5, 0, 0, -1, -8, -3], '5/3'), ([5, 1, 0, 1, -1, -4, -3], '-5/9216'), ([5, 1, 1, 0, -1, -4, -3], '-1/2304'), ([5, 1, 2, 0, -1, -4, -3], '1/512'), ([5, 2, 0, 1, -1, -5, -3], '-17/2304'), ([5, 2, 1, 0, -1, -5, -3], '-17/768'), ([5, 3, 0, 0, -1, -6, -3], '85/2304'), ([5, 3, 1, 0, -1, -6, -3], '-1/192'), ([5, 4, 0, 0, -1, -7, -3], '11/96'), ([5, 5, 0, 0, -1, -8, -3], '35/12'), ([6, 2, 0, 1, -1, -5, -3], '-19/9216'), ([6, 2, 1, 0, -1, -5, -3], '-25/18432'), ([6, 2, 2, 0, -1, -5, -3], '1/512'), ([6, 3, 0, 0, -1, -6, -3], '5/2304'), ([6, 3, 0, 1, -1, -6, -3], '-5/1152'), ([6, 3, 1, 0, -1, -6, -3], '-119/4608'), ([6, 4, 0, 0, -1, -7, -3], '71/2304'), ([6, 5, 0, 0, -1, -8, -3], '59/72'), ([6, 6, 0, 0, -1, -9, -3], '35/36'), ([7, 3, 0, 1, -1, -6, -3], '-1/512'), ([7, 3, 1, 0, -1, -6, -3], '-35/18432'), ([7, 4, 0, 0, -1, -7, -3], '5/768'), ([7, 4, 1, 0, -1, -7, -3], '1/1536'), ([7, 5, 0, 0, -1, -8, -3], '3/128'), ([7, 6, 0, 0, -1, -9, -3], '5/6'), ([8, 4, 0, 1, -1, -7, -3], '-1/2304'), ([8, 4, 1, 0, -1, -7, -3], '-1/1024'), ([8, 5, 0, 0, -1, -8, -3], '13/3072'), ([8, 6, 0, 0, -1, -9, -3], '17/144'), ([8, 7, 0, 0, -1, -10, -3], '5/18'), ([9, 5, 0, 0, -1, -8, -3], '-1/12288'), ([9, 5, 1, 0, -1, -8, -3], '1/3072'), ([9, 6, 0, 0, -1, -9, -3], '13/9216'), ([9, 7, 0, 0, -1, -10, -3], '15/128'), ([10, 6, 0, 0, -1, -9, -3], '-5/18432'), ([10, 7, 0, 0, -1, -10, -3], '1/144'), ([10, 8, 0, 0, -1, -11, -3], '5/128'), ([11, 7, 0, 0, -1, -10, -3], '-1/4608'), ([11, 8, 0, 0, -1, -11, -3], '5/768'), ([12, 9, 0, 0, -1, -12, -3], '5/2304')]")};assert {k:v for k,v in t.items()if v}==expected
 print('PASS exact compressed cosine polynomial to IR-subtracted angular table')
