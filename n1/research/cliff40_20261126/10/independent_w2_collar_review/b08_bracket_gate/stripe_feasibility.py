from fractions import Fraction as Q
def check_ratio(c,C,h,k):
 assert c>0 and C>=0 and 0<h<=min(Q(1,4),c/(512*(1+C)))
 exact=k/(2*c-256*C*h*(1+4*h))
 cap=k/c*(1+C)/(2+C)
 assert exact<=cap<k/c
 return exact,cap
for C in map(Q,(0,1,20,1000)):
 c=Q(1);h=c/(512*(1+C));k=Q(183,50)
 print('synthetic sensitivity C,h,sharpened,uniform cap',C,h,*check_ratio(c,C,h,k))
# Exact scalar witness obeying Income; it is not a generated native history.
w=Q(1,4); ell=Q(1); b=Q(1,4); actual_C=Q(1,4); r=Q(1)
F=lambda d:d; paid=lambda d:F(d)-(r-actual_C/ell)*ell
assert abs(F(0))<=ell*w/2 and 0<F(w) and F(-w)<0
assert paid(w)==Q(-1,2)
print('admissible scalar reset root:',0,'Eq17 maximum on admissible dial:',paid(w))
# Sharp necessary / guaranteed dial cut under only the slope band.
w=Q(1); M=Q(1,4)
assert Q(3,2)*(2*M/3)==M and Q(1,2)*(2*M)==M
print('sharp necessary rightward dial >',2*M/3,'worst-case sufficient >',2*M)
