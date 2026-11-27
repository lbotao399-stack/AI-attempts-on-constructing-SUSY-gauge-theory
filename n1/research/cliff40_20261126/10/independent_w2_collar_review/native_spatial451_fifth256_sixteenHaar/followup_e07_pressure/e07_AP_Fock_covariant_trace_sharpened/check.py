from fractions import Fraction as F
import itertools,json,math
c=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
xs=list(itertools.product(range(6),repeat=3));n=1296
def ret(k,d=0):
 return sum((1/(4-c[i]-c[j]-c[l]))**k*(1 if not d else 2*c[i]**2-1) for i,j,l in xs)/216
m2,m22,m4,m6=ret(2),ret(2,2),ret(4),ret(6)
b=F(3,2)*m2+F(1,2)*m22
assert b<F(145,1000)<1
u=b/(1+b)**2
tau=F(1,16)
assert F(5,4)**2>F(3,2)
delta=F(1,2)*(tau-F(16,441))
Qcap=n*(m2/4-tau/4+delta/4+tau*u)
old_regular=3*Qcap+F(3,2)*n*m4
new=3*Qcap+F(15,16)*n*m4+n*m6
assert Qcap<F(23172,1000) and new<104 and new<old_regular
print(json.dumps({'native_covariant_M2_displacement2':str(m22),'native_L2_mean_upper':float(b),'native_Z_sq_mean_upper':float(u),'native_bipartite_weighted_Q_F_sq_upper':float(Qcap),'old_paired_square_method_sharpened_nats_upper':float(old_regular),'new_centered_physical_Fock_nats_upper':float(new),'certified_decimal_upper_nats':104,'remaining_scalar_heat_nats_using_104_cap':97*math.log(10)+math.log(3.16)-104,'scope':'actual uniform Fock and physical K0 normalized S1, not true C6 or native endpoint'}))

