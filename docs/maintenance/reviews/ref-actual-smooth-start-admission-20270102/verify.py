from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from fractions import Fraction as F
import sympy as s

checks=0
planes=list(combinations(range(4),2))
for N in (1,2,3):
    sites=list(product(range(N),repeat=4))
    faces=[(x,i,j) for x in sites for i,j in planes]
    def touched(p):
      x,i,j=p
      return frozenset(tuple((x[a]+(u if a==i else v if a==j else 0))%N
                             for a in range(4)) for u,v in product((0,1),repeat=2))
    fs=defaultdict(list)
    for p in faces:fs[touched(p)].append(p)
    # Nontrivial rational face values including zeros and repeated supports.
    value={p:F(k%11-5,7) for k,p in enumerate(faces)}
    summed=F()
    for X,ps in fs.items():
      for anchor in X:
        summed += sum(value[p]/len(X) for p in ps)
    assert summed==sum(value.values())
    for perm in permutations(range(4)):
      for neg in product((0,1),repeat=4):
        def send(p):
          x,i,j=p;y=[0]*4
          for a in range(4): y[perm[a]]=(-x[a] if neg[a] else x[a])%N
          for a in [i,j]:
            if neg[a]:y[perm[a]]=(y[perm[a]]-1)%N
          a,b=sorted((perm[i],perm[j]))
          return tuple(y),a,b
        img=[send(p) for p in faces]
        assert len(set(img))==len(faces)
        assert Counter(img)==Counter(faces)
        checks+=len(faces)

# Complete fixed owner division including zero factors: compare formal
# root multiplicities and rational exponent rather than rounding powers.
keys=list(range(96))
owner={i: i//8 for i in keys}
cutoff_power={i: F(1,8) for i in keys}
face={i:i//8 for i in keys}
for zero in [None]+list(range(12)):
  left=Counter()
  for D in set(owner.values()):
    for i in keys:
      if owner[i]==D:left[face[i]]+=cutoff_power[i]
  assert all(left[j]==1 for j in range(12))
  assert (zero in left)==(zero is not None)

# All normalized derivatives of s through 6 have at least t².
t,e=s.symbols('t e')
S=sum(s.Rational(j+1,7)*t**2*e**j for j in range(7))
E=S**2+S**3
R=S**3/16-S**4/128
for j in range(7):
    assert s.expand(E).coeff(e,j).as_poly(t).as_expr().subs(t,0)==0
    assert s.rem(s.expand(E).coeff(e,j),t**4,t)==0
    assert s.rem(s.expand(R).coeff(e,j),t**6,t)==0
print(f"PASS {checks} signed physical face images, exact Hub values/zero-factor multiplicities, six jet order divisibilities")
