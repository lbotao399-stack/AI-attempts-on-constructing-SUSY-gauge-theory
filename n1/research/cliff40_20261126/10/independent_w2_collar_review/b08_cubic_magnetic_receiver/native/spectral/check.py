from fractions import Fraction as F
def block(d,o): return d+2*o,d-o
def cut(o,d,df): return o-(df-d)/2,o+df-d
for i in range(1,8):
 d=F(i,5)
 for j in range(-5,11):
  o=j*d/10
  S,A=block(d,o)
  assert min(S,A)>=0
  assert 3*o==S-A and 3*S==9*d-6*A
  assert -d/2<=o<=d
  assert 3*S <= 9*d-6*(A/2)
  for k in range(1,7):
   tail=F(k,7)
   lo,hi=cut(o,d,d+tail)
   for l in range(-5,11):
    oto=o+l*tail/10
    assert lo<=oto<=hi
   assert lo==o-tail/2 and hi==o+tail
print('PASS exact native receiver algebra and 10752 head/tail comparisons; no evaluated Wilson spectrum')
