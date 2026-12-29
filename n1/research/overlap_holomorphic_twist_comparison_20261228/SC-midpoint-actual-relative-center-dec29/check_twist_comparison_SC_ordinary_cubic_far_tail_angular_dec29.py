from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial
# independent angular leading term: ∂G(h) ∂²G(a,b), a·b=0;
# all emitted extra Taylor degree 3, both spectator offsets degree0.
def parity(seq):return (-1)**sum(a>b for i,a in enumerate(seq)for b in seq[i+1:])
def eps(a,b,c):return parity((a,b,c)) if len({a,b,c})==3 else 0
def lab(p,a,b,col):return (a+(p=='n'),b+(p=='m'),col)
opp={'n':'m','m':'n'}
out=defaultdict(F);rawterms=0
for cp in 'nm':
 csg=1 if cp=='n' else -1
 bdir=opp[cp]
 for hidx,hard in enumerate('nm'):
  surv=opp[hard]
  for emit in 'nm':
   pref=-1 if emit=='n' else 1
   n=sum(d=='n'for d in (hard,opp[emit],bdir));m=3-n
   for a,b in [(i,3-i)for i in range(4)]:
    if (a,b)!=(n,m):continue
    # Angular moment divided by emitted Taylor factorial exactly independent.
    ang=F(factorial(n)*factorial(m),4*6*8*factorial(a)*factorial(b))
    assert ang==F(1,192)
    for sc,bc,ec in product(range(3),repeat=3):
     col=eps(ec,bc,sc)
     if not col:continue
     seq=[lab(surv,0,0,sc),lab(cp,0,0,bc),lab(emit,a,b,ec)]
     if len(set(seq))<3:continue
     key=tuple(sorted(seq));sign=csg*((-1)**hidx)*pref*col*parity(seq)
     out[key]+=sign*ang;rawterms+=1
assert not any(out.values())
print("leading degree3 radial log-tail coefficient: all",len(out),"candidate output monomials cancel,",rawterms,"signed allocations")
print("angular moment 1/192 with Taylor factorial; next asymptotic homogeneous term integrable r^-5")
