from fractions import Fraction as F
a0,a1=F(8660,10000),F(8661,10000)
assert a0*a0<F(3,4)<a1*a1
h=F(1,2592)
x=lambda r:(r+1/r)/2
for hb,sb,rl,rh in ((F(0),F(0),F(3,5),F(2,5)),(F(3,2),F(3,4),F(3,10),F(1,4))):
 l,u=2+hb-a1-h,2+hb-a0+h
 C=1+F(1,4)+sb
 assert (u+C/l)/2 < x(rl)
 assert (l+C/u)/2 > x(F(3,4))
 l,u=2+hb-h,2+hb+h
 C=2+sb
 assert (l+C/u)/2 > x(rh)
 assert rl/rh>=F(6,5)
assert (1-F(3,4)**12)/(1+F(3,4)**36)>F(1,2)
assert F(6,5)**12/2>2
# Path coefficient reduces to (1+z)(1+z+z²), killing exact cube roots.
w=[1,2,2,1]
assert w==[1,1+1,1+1,1]
assert [sum(w[i] for i in range(k,len(w),3)) for k in range(3)]==[2,2,2]
assert F(2,36**2)>h
print('PASS native AP roots across bare cap, exact alias cancellation, strict nonzero local-frequency coefficient')
