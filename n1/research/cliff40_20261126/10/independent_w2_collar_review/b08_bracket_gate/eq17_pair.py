from fractions import Fraction as Q
# SU(2) represented by unit quaternions: tau(VQ*) is their Euclidean dot.
def dot(v,q): return sum((x*y for x,y in zip(v,q)),Q(0))
def conj_j(q): return (q[0],-q[1],q[2],-q[3])
v=(Q(24,25),Q(7,25),Q(0),Q(0)); i=(Q(1),Q(0),Q(0),Q(0))
# two changed edges; exact one common global conjugation, not independent edge flips
qs=[(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(5,13),Q(-12,13),Q(0),Q(0))]
assert all(dot(q,q)==1 for q in [v,i,*qs])
def S(qs): return sum(dot(v,q)-dot(i,q) for q in qs)
s0,s1=S(qs),S(map(conj_j,qs))
a=(s0+s1)/2; b=(s0-s1)/2; price=2*(1-v[0])
assert a==(v[0]-1)*sum(q[0] for q in qs)
assert b==v[1]*sum(q[1] for q in qs)
assert -price <= a <= price and b!=0
print('exact SU2 paired exponents (k=1)',s0,s1,'A',a,'B',b,'price',price)
# Exact interval products in Eq.17; T<0 needs the upper kinetic endpoint.
def lo(T,L): return min(T*x for x in L)
assert lo(Q(-2),(Q(1),Q(3)))==-6
# K can be independently replayed with channel difference; finite test fixture is not native calibration.
kin,bg=Q(7,5),Q(-2,7)
G=lambda beta: beta*kin+bg
assert G(1)-G(0)==kin and (G(Q(5,3))-G(Q(1,3)))/Q(4,3)==kin
print('K channel subtraction and negative T interval controls: PASS')
