from fractions import Fraction as F

def dot(u,v): return sum(x*y for x,y in zip(u,v))
def mul(a,v): return tuple(a*x for x in v)
def sub(u,v): return tuple(x-y for x,y in zip(u,v))

def direct(rows):
 z=sum(w*dot(u,u) for w,u,_,_ in rows)
 ds=sum(w*dot(u,b) for w,u,b,_ in rows)
 dt=sum(w*dot(c,u) for w,u,_,c in rows)
 dst=sum(w*dot(c,b) for w,_,b,c in rows)
 return dst/z-ds*dt/z**2

def split(rows):
 z=sum(w*dot(u,u) for w,u,_,_ in rows); assert z>0
 m=n=mn=perp=zero=F(0)
 for w,u,b,c in rows:
  a=dot(u,u)
  if not a:
   zero += w*dot(c,b)/z
   continue
  v=w*a/z; bs=dot(u,b)/a; cs=dot(u,c)/a
  m+=v*bs; n+=v*cs; mn+=v*bs*cs
  perp+=v*dot(sub(c,mul(cs,u)),sub(b,mul(bs,u)))/a
 return perp,mn-m*n,zero

def row(w,u,b,c): return F(w),*(tuple(map(F,v)) for v in (u,b,c))

def main():
 r=[row("1/2",(1,),(1,),(-1,)),row("1/2",(2,),(-2,),(2,))]
 assert direct(r)==F(-16,25) and split(r)==(0,F(-16,25),0)
 same=[(w,u,b,b) for w,u,b,_ in r]
 assert direct(same)==F(16,25) and split(same)==(0,F(16,25),0)
 p=[row("1/2",(1,0),(1,2),(2,3)),row("1/2",(2,0),(-2,2),(4,1))]
 assert direct(p)==split(p)[0]==F(8,5) and split(p)[1:]==(0,0)
 zeros=[row("1/2",(1,0),(1,2),(2,3)),row("1/2",(0,0),(1,0),(-1,0))]
 assert direct(zeros)==5 and split(zeros)==(6,0,-1)
 print('PASS conditional-vs-annealed covariance, cross negative, Gram positive and zero-support contact')
if __name__=='__main__':main()
