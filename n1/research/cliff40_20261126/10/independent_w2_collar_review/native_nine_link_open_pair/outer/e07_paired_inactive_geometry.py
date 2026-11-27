from fractions import Fraction as F
from collections import Counter
# Reuse exact graph enumerator without numerical sign certification.
exec(open('e07_nine_outer_open_patch.py').read().split('# Scalar exact outward estimates.')[0])
def mul(x,y):
 w=x[0]*y[0]-sum(x[i]*y[i]for i in [1,2,3])
 v=tuple(x[0]*y[i]+y[0]*x[i]+x[1+i%3]*y[1+(i+1)%3]-x[1+(i+1)%3]*y[1+i%3]for i in [1,2,3])
 return (w,*v)
def inv(x):return (x[0],*(-t for t in x[1:]))
eps=F(1,200);c=(1-eps**2)/(1+eps**2); s=2*eps/(1+eps**2)
I=(F(1),F(0),F(0),F(0)); X=(c,s,0,0); Y=(c,0,s,0); Xm=inv(X)
D=(5,0,0,0)
def link(x,a,ell):
 return {0:I,1:(Xm if x[0]==ell or x==D else X),2:Y,3:I}[a]
def word_val(x,word,ell):
 r=I
 for a,j in word:
  if j<0:x=sh(x,a,j)
  v=link(x,a,ell)
  if j<0:v=inv(v)
  r=mul(r,v)
  if j>0:x=sh(x,a,j)
 return r
S=[]
for ell in (1,2):
 incount=Counter(word_val(x,plane(a,b),ell)[0]for x in L for a,b in dirs if not set(word(x,plane(a,b)))&A)
 S.append(incount)
assert S[0]==S[1] and sum(S[0].values())==7722
active1=[word_val(x,plane(a,b),1)[0]for x,a,b in inc]
active2=[word_val(x,plane(a,b),2)[0]for x,a,b in inc]
assert active1==active2
# The Haar isometry inverts exactly the original 432 direction-1 links on time sheets 1,2.
K={(x,1)for x in L if x[0] in (1,2)}
assert len(K)==432 and not K&A
assert all((inv(link(x,a,1)) if (x,a)in K else link(x,a,1))==link(x,a,2)for x in L for a in range(4))
print('same exact inactive Wilson plaquette histogram',[(str(z),n)for z,n in sorted(S[0].items())],'count',sum(S[0].values()))
print('paired exact anchor map matches all 5184 fields, inverts 432 entirely exterior links, active plaquette scalars also match at base')
