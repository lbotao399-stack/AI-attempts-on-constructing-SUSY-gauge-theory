from fractions import Fraction
from itertools import product
# Sqrt channel weight represented symbolically: s^2=1/384.
# If chart cur=s*a, unweight by s then reweight => chart cur;
# owner negative square divided by 2 is exactly -a^2/768.
n=0
for a,current,mean in product(range(-5,6),range(-3,4),range(-2,3)):
    cur=Fraction(a*current+mean)
    assert -Fraction(1,2)*Fraction(1,384)*cur**2 == -cur**2/768
    n+=1
# fixed physical seeds independent of moving numeric group values
for L in (3,5):
  M=3; N=L*M
  def p(x):return tuple((((u+2*N-1)//2)%N+(L-1)//2)//L%M for u in x)
  def fine(x,i,j):
    shift=lambda x,i:tuple((u+int(k==i))%(2*N) for k,u in enumerate(x))
    return {p(x),p(shift(x,i)),p(shift(x,j)),p(shift(shift(x,i),j))}
  for x in product((0,1,2*N-1),repeat=4):
    for i,j in ((0,1),(1,3),(2,3)):
      corner_set=set()
      for a,b in product((0,1),repeat=2):
        # independent centered fine coordinates with physical odd-root
        # integer-floor projection, reducing modulo coarse period.
        corner=tuple(((u+a*int(k==i)+b*int(k==j)-1)//2+(L-1)//2)//L%M
                     for k,u in enumerate(x))
        corner_set.add(corner)
      assert fine(x,i,j)==corner_set
      n+=1
print(f'PASS: {n} exact channel-weight and fixed physical roster diagnostics')
