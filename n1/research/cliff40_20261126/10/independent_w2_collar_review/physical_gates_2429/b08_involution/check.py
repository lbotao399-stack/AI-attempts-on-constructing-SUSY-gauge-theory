from fractions import Fraction as F
N=36
q=(F(3,5),F(4,5)); qi=(q[0],-q[1])
U=lambda t:q if t%N in (1,12,13) else (F(1),F(0))
v=lambda t:sum(a*b for a,b in zip(U(t+1),U(t)))
nontriv={t for t in range(N) if v(t)!=1}
assert nontriv=={0,1,11,13} and all(v(t)==q[0] for t in nontriv)
mir={t for t in range(N) if v(-t-1)!=1}
assert mir=={35,34,24,22} and not (nontriv&mir)
theta=F(1,10**17)
assert F(2,5)-8*theta>0
assert F(32,25)-F(1700000000000)*theta>F(1279,1000)
e=432*8*36**3*theta**2
# exp(2 e)-1 <= 2e/(1-2e)
assert 2*(4*(1-F(24,1001))-F(16,25))>F(652,100)
assert 2*(4*(1-F(24,1001))-F(16,25))-1700000000000*theta-20*2*e/(1-2*e)>F(13,2)
print('PASS genuine periodic Wilson-loop reflection obstruction and positive native clipped-port bounds')
