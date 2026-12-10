"""R121 temporal-jet finite certificates, no third-party packages / random inputs."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
from hashlib import sha1

root=Path(__file__).resolve().parent.parent
blobs={'r119_research/central119.md':'f7aac9a505ea9fe77da209703c237b039ab12482','r119_research/long_dtn119.md':'695a471e40be959e60c88169d28be7bff888f664','r120_research/revisit120.md':'8e03d4c5de59a08289558215a78ae1480ab8e054','r120_research/revisit_review120.md':'253f5b2c553dd8e5b5e6cd52b657da46f8ccc383','r120_research/verify_revisit120.py':'08815404c76324d86d6c8484cf03934105ff032c'}
for k,v in blobs.items():
 s=(root/k).read_bytes(); assert sha1(f'blob {len(s)}\0'.encode()+s).hexdigest()==v,k

# Deliberately noncommuting 2-by-2 exact matrices; independent enumeration
# inspects the stopped suffix and checks it on words with repeated positions.
I=(1,0,0,1); O=(0,0,0,0)
A=[(1,1,0,1),(1,0,-1,1),(0,1,-1,0)]; B=[(1,-1,0,1),(1,0,1,1),(0,-1,1,0)]
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def times(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0,1)) for i in (0,1) for j in (0,1))
def word(w):
 t=I
 for a in w:t=times(t,a)
 return t
assert times(A[0],A[1])!=times(A[1],A[0]); cases=0
for n in range(9):
 for v in range(8):
  ids=[((v+1)*k*k+(v//2)*k+v)%3 for k in range(n)]
  for h in range(1,n+2):
   retained=O; remainder=O
   for j in range(min(n,h)+1):
    for marked in combinations(range(n),j):
     leaf=[]
     for k,e in enumerate(ids):
      leaf.append(minus(B[e],A[e]) if k in marked else B[e] if j==h and k>marked[-1] else A[e])
     if j==h:remainder=plus(remainder,word(leaf))
     else:retained=plus(retained,word(leaf))
   assert plus(retained,remainder)==word([B[e] for e in ids]); cases+=1

# Elementary transfer of visits even when both clock colors use same link.
spend=0
for a,b,c in product(range(5),repeat=3):
 for y in range(b+1):
  assert (a+b-y)+y==a+b
  for z in range(c+1):
   L=a+b+c; h=y+z
   assert y*(a+b)+z*c<=h*L; spend+=1

z=Q(1,20000); eta=Q(1,1000); sbar=Q(13668,100000); splus=Q(13669,100000)
assert 0<4-5*sbar and (4-5*sbar)**2<11 # small physical root below sbar
assert sbar*(1+z)<splus
assert 10*eta/7+Q(1,1000)<Q(1,400)
assert sum(Q(10**k,factorial(k)) for k in range(18))>10000  # log(10^4)<10
# Exact positive-term upper enclosure for exp(x).
def expup(x,n=25):
 assert 0<=x<n+2
 return sum(x**i/factorial(i) for i in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
assert Q(14,100)*expup(Q(96,100)*Q(27,100)+Q(1,400)+Q(1,1000))<Q(185,1000)
assert expup(Q(96,100)*Q(39,10))<50
assert Q(7,10)*expup(Q(1,400)+Q(1,1000))<1
assert 4**2*(z*z/64)==z*z/4
bc=0
for n in range(30):
 for h in range(n+1):
  assert comb(n,h)*z**h<=(1+z)**n
  assert sum(comb(n,k)*10**k for k in range(h+1))<=10000**h*(1+Q(1,1000))**n
  bc+=1
print(f'OK blobs={len(blobs)}, stopped_noncommuting_words={cases}, spend_cases={spend}, exact_binomial_pairs={bc}, tilt/shell/gain rational checks passed.')
