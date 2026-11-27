from fractions import Fraction as F
n=43**4; R=21; e=F(1,10**22); cut=F(1,512*n*n)
assert 32*R*e<cut and 176*n*R*e+6*e<F(1,2)
d=600*n*R*e
assert 2*(176*n*R*e+6*e)<d and 46*d<F(1,10**9)
assert F(861330722,10**11)-46*d>F(861330,10**8)
assert F(861330729,10**11)+46*d<F(861332,10**8)
assert -F(1388360650,10**11)-46*d>-F(1388362,10**8)
assert -F(1388360637,10**11)+46*d<-F(1388359,10**8)
r=F(1,1024); w=4*r/(1-r)**2
assert 34*w<F(1,2)
tail=1224*(e/r)**4/(1-(e/r)**2)
assert tail<e**2/4
assert F(2526,2000)*e**2-tail>e**2
q=((1-e*e)/(1+e*e),2*e/(1+e*e))
assert sum(k*k for k in q)==1 and 0<q[0]<1 and q[1]>0
print("PASS exact native cutoffs and normalized two-sided contact margins; moved full chi-chi floor", e**2)

