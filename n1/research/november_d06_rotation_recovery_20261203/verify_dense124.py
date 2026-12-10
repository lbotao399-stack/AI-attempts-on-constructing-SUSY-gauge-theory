from fractions import Fraction as F
from math import factorial,ceil
from pathlib import Path
from hashlib import sha1
from itertools import product
here=Path(__file__).resolve().parent
p=(here/'mask124.md').read_bytes()
assert sha1(f'blob {len(p)}\0'.encode()+p).hexdigest()=='b975373b025512b543e4e9449a160a1122cdaecc'
w=F(221,100); ch=lambda w: (w+1/w)/2
assert F(3,4)*ch(w)<F(999,1000)
assert 2*(ch(F(37,10))-1)<2
x=F(7929,10000); n=20
assert sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1)) < w
assert F(473,1000)*x>F(3,8)
for deg,(step,mil) in enumerate(zip((580,370,298,260,237,221),(214,287,345,393,435,473)),1):
 W=F(step,100); H=F(mil,1000); x=F(3,8)/H
 assert deg*(ch(W)-1)<2
 n=42
 assert sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1)) < W
count=0
for tags in product(range(7),repeat=5):
 for c,H in [(2,5),(1,4),(5,2),(3,6)]:
  U=max(c,H); ts=[min(U,j) for j in tags if j>=c]
  assert (sum(ts)>=H)==(sum(j for j in tags if j>=c)>=H)
  if sum(ts)>=H: assert sum(ts[:ceil(F(H,c))])>=H
  count+=1
print(f'PASS pinned full grade lift; original uniform tube 2.21, degree-two tube 3.7; .473 log 2.21 > .375; {count} finite saturated membership/certificate fixtures.')
