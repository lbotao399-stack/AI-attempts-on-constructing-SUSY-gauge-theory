from fractions import Fraction as F
x=list(map(F,('1/4','1/2','2','4')))
a=[4,11,1,8];b=list(reversed(a))
M=lambda w,j:sum(F(q,24)*r**j for q,r in zip(w,x))
assert all(M(a,j)==M(b,j) for j in(-1,0,1))
assert M(a,2)-M(a,-2)>0>M(b,2)-M(b,-2)
for w in(a,b):
 assert M(w,1)**2<=M(w,2)*M(w,0)
 assert M(w,-2)<=(F(1,4)+4)*M(w,-1)-M(w,0)
print('PASS exact matched native moment obstruction and compact-support secant certificates')
print('matched moments',*[str(M(a,j)) for j in (-1,0,1)],'opposite target',M(a,2)-M(a,-2),M(b,2)-M(b,-2))
