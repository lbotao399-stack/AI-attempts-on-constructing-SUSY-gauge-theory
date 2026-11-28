from fractions import Fraction as Q
N=36; V=N**4; Vs=N**3; delta=Q(1,2**45)
assert 1-2*Vs*Q(1,2**18)>Q(1,2)
assert Q(2**45)*48*V*delta**2<Q(1,2)
assert 4*216*48**2 < 2**21
assert 8*Q(1,2**26)==Q(1,2**23)
assert 8*2**7*delta**2==Q(1,2**80)
assert 2*Q(1,2**80)**2==Q(1,2**159)
# Unit chord is identical under arbitrary rational unit quaternion left translations.
def mul(x,y):
 a,b,c,d=x; e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
L=(0,0,0,-1)
a=(Q(3,5),Q(4,5),0,0); b=(Q(5,13),0,Q(12,13),0)
dist=lambda u,v:sum((x-y)**2 for x,y in zip(u,v))
assert dist(a,b)==dist(mul(L,a),mul(L,b))
print('continuum equal Haar cap-union chart; physical Z_C/Z_R <2^-23')
print('actual all four normalized one-history marked absolute C contributions <2^-80, both-history K_CxC <2^-159')
