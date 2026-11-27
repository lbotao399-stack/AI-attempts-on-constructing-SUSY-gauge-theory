from fractions import Fraction as Q
def calc(w,A,B,C):
 d=sum(w);assert d
 E=lambda v:sum(x*y for x,y in zip(w,v))/d
 covariance=E([a*b for a,b in zip(A,B)])-E(A)*E(B)
 second=lambda v,k:-(E(k)+E([x*x for x in v])-E(v)**2)
 plus=second([a+b for a,b in zip(A,B)],[2*c for c in C])
 minus=second([a-b for a,b in zip(A,B)],[-2*c for c in C])
 z=-(covariance+E(C));assert (plus-minus)/4==z
 return z
A=[Q(1),Q(-1),Q(2),Q(-2)]
B=[Q(2),Q(2),Q(3),Q(3)]
C=[Q(1),Q(-1),Q(2),Q(-2)]
assert calc([4,4,-1,-1],A,B,C)==0
v=calc([4,3,-1,-1],A,B,C)
assert v==Q(-7,25)
print("signed reflection pair gives zero; imbalance mixed =",v)
