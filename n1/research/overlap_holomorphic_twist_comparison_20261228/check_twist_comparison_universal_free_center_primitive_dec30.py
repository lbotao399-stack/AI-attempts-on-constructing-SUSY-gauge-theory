"""Universal free geometric BM center primitive in relative b,c jets.
Checks explicit SB/SC and signed swap; primary input only for exact exterior helpers.
"""
from pathlib import Path
from hashlib import sha256
import sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
source=p.read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode();exec(src[:src.index('Y0=mul(B,S)')])
def comps(n,k):
 if k==0:
  if not n:yield ()
 elif k==1:yield (n,)
 else:
  for i in range(n+1):
   for tail in comps(n-i,k-1):yield (i,)+tail
def integ(a,b,t0,t1):return sum(F(comb(b,k)*(-1)**(b-k),a+k+1)*(t1**(a+k+1)-t0**(a+k+1)) for k in range(b+1))
def eps2(i,l):return (1 if i==0 else -1)if i!=l else 0
def jp(A,B,t0,t1):
 out=defaultdict(F)
 for (ae,ao),av in A.items():
  for (be,bo),bv in B.items():
   for orient in [0,1]:
    cs=ao if orient==0 else bo; bs=be if orient==0 else ae
    for ci,cj in enumerate(cs):
     for bi,bj in enumerate(bs):
      if cj[2]!=bj[2]:continue
      a=sum(cj[:2]);b=sum(bj[:2]);n=a+b+1
      sig=(-1)**(ci+a) if orient==0 else (-1)**(len(ao)+ci+b)
      eA=ae if orient==0 else ae[:bi]+ae[bi+1:]
      eB=be[:bi]+be[bi+1:] if orient==0 else be
      oA=ao[:ci]+ao[ci+1:] if orient==0 else ao
      oB=bo if orient==0 else bo[:ci]+bo[ci+1:]
      tagged=[(0,0,x)for x in eA]+[(1,0,x)for x in eB]+[(0,1,x)for x in oA]+[(1,1,x)for x in oB]
      k=len(tagged)
      if not k:continue
      for i,l in [(0,1),(1,0)]:
       N=cj[0]+bj[0]+(l==0);M=cj[1]+bj[1]+(l==1)
       for xs in comps(N,k):
        for ys in comps(M,k):
         den=1;pa=pb=0
         for (side,odd,_),x0,y0 in zip(tagged,xs,ys):
          den*=factorial(x0)*factorial(y0)
          if side==0:pa+=x0+y0
          else:pb+=x0+y0
         coef=av*bv*sig*eps2(i,l)*F(factorial(N)*factorial(M),(n+1)*den)*integ(pa,pb,t0,t1)
         if not coef:continue
         for d in range(k):
          e=[];o=[]
          for j,((side,odd,u0),x0,y0) in enumerate(zip(tagged,xs,ys)):
           u=(u0[0]+x0+(j==d and i==0),u0[1]+y0+(j==d and i==1),u0[2])
           (o if odd else e).append(u)
          for key,v in mono(e=tuple(e),o=tuple(o),c=coef).items():out[key]+=v
 return clean(out)
for th in [F(0),F(1,2),F(3,4)]:
 assert jp(S,B,F(1),th)==sc(L,-(th-1)**2/3)
 assert jp(S,C,F(1),th)==sc(r,(th-1)**2*(2*th+1)/12)
 for A,B0 in [(S,B),(B,S),(S,C),(C,S),(C,C),(B,C)]:
  parityAB=(len(next(iter(A))[1])*len(next(iter(B0))[1]))%2
  x0=jp(A,B0,F(1),th);x1=sc(jp(B0,A,F(0),1-th),(-1)**parityAB)
  assert x0==x1
 assert jp(S,S,F(1),th)==jp(B,B,F(1),th)=={}
print('PASS universal free primitive formula, SB/SC exact angular identities, signed swap incl odd-odd and mixed orientation')
print('Scope: free geometric one-contraction primitive; no actual absolute product or all-loop comparison')