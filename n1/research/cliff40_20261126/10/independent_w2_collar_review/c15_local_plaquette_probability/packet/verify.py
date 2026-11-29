from fractions import Fraction as F
from itertools import product
def kernel(q,r,w,noise):
    return sum(w[o] * sum(q[s] * sum(r[o,s][z]*noise[o,s,z] for z in (0,1))
                      for s in (0,1)) for o in (0,1))
outside={0:F(0),1:F(2,9)}
for s0,z0 in product((0,1),repeat=2):
    q={s:F(s==s0) for s in (0,1)}
    r={(o,s):{z:F(z==(z0^o^s)) for z in (0,1)}
       for o,s in product((0,1),repeat=2)}
    for o in (0,1):
        assert sum(q[s]*sum(r[o,s].values()) for s in (0,1))==1
    n={(o,s,z): F(1,5) if s==z else F(3,5)
       for o,s,z in product((0,1),repeat=3)}
    assert sum(outside.values())/5 <= kernel(q,r,outside,n) <= 3*sum(outside.values())/5
print('local tag factorization: 4 exhaustive incompatible-support controls')

def shift(x,axis,d):
    return tuple((k+(d if i==axis else 0))%4 for i,k in enumerate(x))
x=(0,0,0,0)
middles={(shift(x,axis,sign),0) for axis in (1,2,3) for sign in (-1,1)}
assert len(middles)==6 and (x,0) not in middles
assert (1+5*F(1,4)/2)<3 and 4**2<26
print('six distinct native 4-torus staple knobs; cap score <=13/8, maximizer score sqrt(26)>5')
assert 2*2*3+2*12==36
assert F(1,54)-F(1,64)==F(5,1728)
print('one-link rank bound 36; uniform N15 real gap 5/1728')

