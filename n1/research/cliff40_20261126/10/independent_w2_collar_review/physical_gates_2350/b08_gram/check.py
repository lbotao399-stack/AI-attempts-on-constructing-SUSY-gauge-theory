from fractions import Fraction as F
from itertools import product
from math import prod
J=F(9,10);W=[]
for s in product((-1,1),repeat=6):
 w=prod(1+J*s[i]*s[(i+1)%6] for i in range(6))
 W.append((w,s[0]*s[1],s[0]*s[5]))
Z=sum(w for w,x,y in W);E=lambda f:sum(w*f(x,y) for w,x,y in W)/Z
c=E(lambda x,y:x*y);g=E(lambda x,y:(x-y)**2)
assert E(lambda x,y:x-y)==0 and g==2-2*c and 0<g<F(1,4)
assert c!=E(lambda x,y:x)*E(lambda x,y:y)
# Distinct replica product does factor; shared replica product does not.
ind=sum(w*v*(x-y)**2*(a-b)**2 for w,x,y in W for v,a,b in W)/Z**2
assert ind==g*g
print('PASS actual character-shape conditional Gram control',g,'versus raw square bound 4; replica factor',ind)
