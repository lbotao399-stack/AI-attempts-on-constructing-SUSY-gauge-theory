"""Exact character multiplicities for gamma-traced displacement in SU(2) free FE quotient.
No physical continuum matching asserted.
"""
import itertools as it
from fractions import Fraction as F
from collections import Counter
planes=list(it.combinations(range(4),2))
perm_sign=lambda p:(-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
# Hodge * e_ij = sign(i,j,k,l) e_kl, oriented epsilon1234=+1.
def hodge(pair):
 rest=tuple(i for i in range(4) if i not in pair)
 return rest,perm_sign(pair+rest)
def wedge_action(pair,p,s):
 i,j=pair;r=(p[i],p[j]);return tuple(sorted(r)),s[i]*s[j]*(1 if r[0]<r[1] else -1)
count=Counter();moment={}
for p in it.permutations(range(4)):
 for s in it.product((-1,1),repeat=4):
  if perm_sign(p)*s[0]*s[1]*s[2]*s[3]!=1:continue
  V=sum(s[i] for i in range(4) if p[i]==i)
  tr2=trstar=0
  for w in planes:
   w1,x=wedge_action(w,p,s)
   tr2+=x*(w1==w)
   w2,y=hodge(w1);trstar+=x*y*(w2==w)
  # traces on eigenspaces by projector (I±*)/2
  a,b=F(tr2+trstar,2),F(tr2-trstar,2)
  count[a,b]+=1;moment.setdefault((a,b),[]).append(V)
assert sum(count.values())==192
print('exact traces',dict(sorted(count.items())))
# χ_1 = a; χ_2=a²−a−1 since spin1⊗spin1=0⊕1⊕2.
# χ_half² = χ0+χ1=b+1; χ_3/2 χ_half = χ1+χ2=b²−1.
def avg(f):return sum(n*f(a,b) for (a,b),n in count.items())/192
rows={
 (0,F(1,2)):avg(lambda a,b:b+1),
 (1,F(1,2)):avg(lambda a,b:a*(b+1)),
 (2,F(1,2)):avg(lambda a,b:(a*a-a-1)*(b+1)),
 (0,F(3,2)):avg(lambda a,b:b*b-1),
 (1,F(3,2)):avg(lambda a,b:a*(b*b-1)),
}
print('target S_R at w9/2',rows);assert list(rows.values())==[1,0,0,0,0]
low={ (F(1,2),0):avg(lambda a,b:a+1),(F(3,2),0):avg(lambda a,b:a*a-1),(F(1,2),1):avg(lambda a,b:(a+1)*b)}
print('same-charge S_L at w7/2',low);assert list(low.values())==[1,0,0]
# Orthogonality F± irreps, vector not contained. 
assert avg(lambda a,b:a*a)==avg(lambda a,b:b*b)==1 and avg(lambda a,b:a*b)==0
assert sum(sum(vs)*a for (a,b),vs in moment.items())==sum(sum(vs)*b for (a,b),vs in moment.items())==0
print('PASS')
# charge2 w4 λDλ same chirality: V=(1/2,1/2), (3/2,1/2), conjugate.
# χ_V=χ_half(L)χ_half(R) and χ_3/2 χ_half=a²−1.
scalar_vector={ (F(1,2),F(1,2)):avg(lambda a,b:(a+1)*(b+1)),
 (F(3,2),F(1,2)):avg(lambda a,b:(a*a-1)*(b+1)),
 (F(1,2),F(3,2)):avg(lambda a,b:(a+1)*(b*b-1))}
print('target V at charge2 w4',scalar_vector);assert list(scalar_vector.values())==[1,0,0]
