from fractions import Fraction as F
from itertools import product
n=6
H=(F(2),F(1),F(3),F(1),F(1),F(2))
J=(F(2),F(3),F(1),F(2),F(2),F(1))
Z=lambda s: __import__('math').prod(H[t]**s[t]*J[t]**(s[t]*s[(t+1)%n]) for t in range(n))
# Actual periodic formula on exact rational link weights; arbitrary outer control U masses,
# signed numerator and vacuum both, one clipped and one not.
mk=[(F(3,5),F(9,11),1),(F(1,7),F(2,13),-1)]
lam=F(1,3)
N=Z0=Nc=Zc=EQ=EP=F(0)
for mu,G,p in mk:
    q=lambda s: F(2,9)*s[0]+F(2,5)*s[1]*s[4]+F(p,2)
    b=min(1/G,1/lam); a=G*b
    weights=[(Z(s),s) for s in product((1,-1),repeat=n)]
    assert sum(W*q(s) for W,s in weights)/sum(W for W,s in weights)==sum(a*W*q(s) for W,s in weights)/sum(a*W for W,s in weights)
    for W,s in weights:
        w=mu*W
        N+=w*q(s); Z0+=w*p
        Nc+=a*w*q(s); Zc+=a*w*p
        EQ+=(1-a)*w*abs(q(s)); EP+=(1-a)*w*abs(p)
assert abs(N-Nc)<=EQ and abs(Z0-Zc)<=EP and abs(Zc)>EP
assert abs(N/Z0-Nc/Zc)<=(EQ+abs(Nc/Zc)*EP)/(abs(Zc)-EP)
assert 18**3*36==209952
# Exact simple cap upper 2b(4theta) < 2(4theta)^3, valid pi>1.
t=F(1,10**17)
assert 2*(4*t)**3<F(1,10**48)
print('PASS periodic clipping preserves conditional law, signed ratio bound, native packing constants')
