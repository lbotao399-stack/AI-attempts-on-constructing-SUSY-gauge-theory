from fractions import Fraction as Q
B=4
ALL=(1<<B)-1
labels=("e0","e0","e1","e2")

def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if not i&j: out[i|j]=out.get(i|j,Q(0))+x*y
 return out
def add(a,b):
 return {k:a.get(k,Q(0))+b.get(k,Q(0)) for k in a.keys()|b.keys()}
def scale(a,x):return {k:x*v for k,v in a.items()}
def sub(m):
 s=m
 while s:
  yield s
  s=(s-1)&m
def ratio(n,d):
 d0=d.get(0,Q(0))
 if not d0:raise ZeroDivisionError("NATIVE_SIGNED_DENOMINATOR_ZERO")
 r={}
 for m in range(ALL+1):
  r[m]=(n.get(m,Q(0))-sum(d.get(s,Q(0))*r[m^s] for s in sub(m)))/d0
 return r
def geom(n,d):
 q=d[0]
 v=scale({k:x for k,x in d.items() if k},-1/q)
 inv=t={0:Q(1)}
 for _ in range(B):
  t=mul(t,v);inv=add(inv,t)
 return mul(n,scale(inv,1/q))
def factors(weights):
 t={0:Q(1)}
 for i,v in enumerate(weights):
  t=mul(t,{0:Q(1),1<<i:Q(v)})
 return t
w1=scale(factors((1,2,3,4)),Q(4))
w2=scale(factors((2,1,1,2)),Q(-1))
d=add(w1,w2)
# Two signed histories, observable constant on each, so every derivative
# from the density/normalizer rather than the bare open word.
n=add(scale(w1,Q(2)),scale(w2,Q(5)))
r=ratio(n,d);r2=geom(n,d)
assert all(r[m]==r2.get(m,Q(0)) for m in range(ALL+1))
assert all(mul(d,r).get(m,Q(0))==n.get(m,Q(0)) for m in range(ALL+1))
assert d[0]==3 and d[1]/d[0]==Q(2,3) and d[2]/d[0]==Q(7,3) and r[ALL]
try: ratio(n,add(w1,scale(w2,Q(4))))
except ZeroDivisionError as e: print(str(e))
else: raise AssertionError("zero signed base accepted")
print("labels",labels,"D0",d[0],"scores",d[1]/d[0],d[2]/d[0],"R4",r[ALL],"two-way-coefficients",len(r))
