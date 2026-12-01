from fractions import Fraction as Q

def det(x):
    a,b,c,d=x
    return a*d-b*c

v=(Q(3),Q(2),Q(4),Q(3))
w=(Q(1),Q(5),Q(2),Q(3))
u,z=det(v),det(w)
assert u>0 and z<0
for r in [Q(1,3),Q(2),Q(11,6)]:
    du,dz=det(tuple(r*x for x in v)),det(tuple(r*x for x in w))
    assert (du,dz)==(r*r*u,r*r*z) and dz/du==z/u
assert det((v[0],2*v[1],v[2],v[3]))<0
e=Q(1,20)
assert 4*203*e+2*e**2==Q(8121,200)<41
print('PASS common-scale signed ratio, incompatible channel-scale counterexample, exact endpoint error budget')
