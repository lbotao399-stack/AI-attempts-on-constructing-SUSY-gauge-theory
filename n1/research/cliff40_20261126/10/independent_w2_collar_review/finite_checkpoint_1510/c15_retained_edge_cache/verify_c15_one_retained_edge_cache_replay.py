from fractions import Fraction as F
from math import factorial, comb
c,s=F(3,5),F(4,5)
q1,q2=(-c,s,0,0),(c,s,0,0)
assert sum(x*x for x in q1)==sum(x*x for x in q2)==1
d=2*c
assert sum((x-y)**2 for x,y in zip(q1,q2))==d*d
assert abs(q2[0]-q1[0])==d
def kernel_score_cov(R):  # R = exp(2 z c), either exact special case or rational enclosure test
    p=(1/(1+R),R/(1+R))
    O=(F(1),F(-1))
    raw=(-c,c) # any common log normalizer cancels
    def val(p,r):
        return sum(x*y*z for x,y,z in zip(p,O,r))-sum(x*y for x,y in zip(p,O))*sum(x*y for x,y in zip(p,r))
    tv=(R-1)/(R+1)
    assert abs(sum(x*y for x,y in zip(p,O))-sum(x*y for x,y in zip(p[::-1],O)))==2*tv
    t,b=val(p,raw),val(p[::-1],raw[::-1])
    assert t==-b
    assert b-t==d*4*R/(1+R)**2
    return b-t
assert kernel_score_cov(F(1))==d # z=0, sharp Grüss term
x=2*c; N=25
lo=sum(x**n/factorial(n) for n in range(N+1))
hi=lo+x**(N+1)/factorial(N+1)/(1-x/(N+2))
assert hi>lo>1
assert F(85,100)<kernel_score_cov(hi)<kernel_score_cov(lo)<F(86,100)
# Full one-link Haar normalization after swapping: exact symmetry/odd terms.
def haar_moment(n):return F(factorial(2*n),4**n*factorial(n)*factorial(n+1))
def haar_pair(a,b):
    return F(factorial(2*a)*factorial(2*b),4**(a+b)*factorial(a)*factorial(b)*factorial(a+b+1))
def projected_even_moment(q,n):
    return sum(comb(2*n,2*a)*q[0]**(2*a)*q[1]**(2*(n-a))*haar_pair(a,n-a) for a in range(n+1))
for n in range(10):
    assert projected_even_moment(q1,n)==projected_even_moment(q2,n)==haar_moment(n)
print("chord=6/5, normalized-TV saturation, z=0 score bound sharp, z=1 derivative flip error in (.85,.86)")
