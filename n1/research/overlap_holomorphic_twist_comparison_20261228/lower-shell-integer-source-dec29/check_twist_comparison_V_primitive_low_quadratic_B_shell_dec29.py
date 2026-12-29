from pathlib import Path
from hashlib import sha256
source=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_bytes()
assert sha256(source).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
src=source.decode()
exec(src[:src.index('Y0=mul(B,S)')])
V0=add(mul(S,P),sc(mul(Z,C),-1))
def Aab(w,a,b):
 out=[]
 for(e,o),v in w.items():
  for k,t in enumerate(o):
   if t[0]>=a and t[1]>=b:
    coeff=factorial(t[0])//factorial(t[0]-a)*factorial(t[1])//factorial(t[1]-b)
    out.append(mono(e=e+((t[0]-a,t[1]-b,t[2]),),o=o[:k]+o[k+1:],c=v*coeff*(-1)**k))
 return add(*out)
# Build every available two-c derivative of low S and Z_v for N<=6.
zv0=dot((1,0),(2,0))
zv=[zv0]
for i in range(3):zv.append(sc(lowering(zv[-1]),F(1,i+1))) # binomial coefficient normalization irrelevant
def wt(w):
 if not w:return -999
 ws={sum(t[0]-t[1] for t in e+o) for e,o in w}
 assert len(ws)==1
 return ws.pop()
from collections import defaultdict
bs=defaultdict(list)
for n in range(2,7):
 for i in range(n-2+1):
  v=dA(S,(i,n-2-i));bs[n,wt(v)].append(v)
 if n>=3:
  for i in range(n-3+1):
   for z0 in zv:
    v=dA(z0,(i,n-3-i));bs[n,wt(v)].append(v)
# Select independent in each weight
for k,vs in list(bs.items()):
 v0=[]
 for v in vs:
  if rank(v0+[v])>len(v0):v0.append(v)
 bs[k]=v0
pp=[]
for (n,w),vs in bs.items():
 if n>4:continue
 for a0 in vs:
  for b0 in bs.get((8-n,2-w),[]):
   v=mul(a0,b0)
   if rank(pp+[v])>len(pp):pp.append(v)
_,co=rp([raise_(w)for w in pp])
pknown=[add(*(sc(pp[i],z)for i,z in a.items()))for a in co]
dknown=[delta(add(Aab(w,2,0),Aab(lowering(w),1,1),sc(Aab(lowering(lowering(w)),0,2),F(1,2))))for w in pknown]
print("Known bilinear derivative-products",len(pp),"spin1",len(pknown),"δ A scalar rank",rank(dknown),"with V",rank(dknown+[V0]))
if rank(dknown)==rank(dknown+[V0]):assert rank(dknown)==7
ans=solve(dknown,V0)[1]
coeff={}
for row in ans:
 j0=next((i for i,x0 in enumerate(row[:-1]) if x0),None)
 if j0 is not None:coeff[j0]=row[-1]/row[j0]
wpar=add(*(sc(pknown[i],v)for i,v in coeff.items()))
Lnew=add(Aab(wpar,2,0),Aab(lowering(wpar),1,1),sc(Aab(lowering(lowering(wpar)),0,2),F(1,2)))
assert delta(Lnew)==V0
print("coeff known parent",coeff,"parent terms",len(wpar),"L terms",len(Lnew))
# formal Cartan axis from prior checker

def cartan(w):return {k:v for k,v in w.items() if all(t[2]==0 for t in k[0]+k[1])}
Xaxis=mono(e=((0,0,0),),o=((1,0,0),(0,1,0),(2,0,0),(1,1,0),(0,2,0)))
k=next(iter(Xaxis))
a=cartan(mul(S,Lnew)).get(k,0)/Xaxis[k]
assert cartan(mul(S,Lnew))==sc(Xaxis,a)
target=(F(-1,8)-a)/6
print("S Lnew Cartan",a,"moved reader target",target)
allaxis=[]
for w in pknown:
 L=add(Aab(w,2,0),Aab(lowering(w),1,1),sc(Aab(lowering(lowering(w)),0,2),F(1,2)))
 ax=cartan(mul(S,L));c=ax.get(k,0)/Xaxis[k];assert ax==sc(Xaxis,c);allaxis.append(c)
assert allaxis==[0]*11
print("Cartan axes of 11 shell parents",allaxis)
def dpre(V,R):
 piv,_=rp([delta(w) for w in V]);u={}
 while R:
  kk=min(R);v=R[kk];assert kk in piv
  ww,z=piv[kk];R=add(R,sc(ww,-v));u=add(u,sc(z,v))
 return add(*(sc(V[j],v)for j,v in u.items()))
Lref=dpre(invbasis(1,3,6),V0)
assert cartan(mul(S,Lref))==sc(Xaxis,F(1,4))
V11=mul(S,dA(S,(2,0)));V12=mul(S,dA(S,(1,1)));V22=mul(S,dA(S,(0,2)))
Y8=add(dA(V11,(0,2)),sc(dA(V12,(1,1)),-2),dA(V22,(2,0)))
Dcol=cartan(qfast(add(Lnew,sc(Lref,-1))))
assert Dcol==sc(cartan(Y8),F(1,24)), (len(Dcol),solve([cartan(Y8)],Dcol))
print("formal first column difference",F(1,24),"new residual",F(1,16)-F(1,24))
