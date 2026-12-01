"""Finite coherent Fock ordering/contact regression; not a physical gauge integration."""
from sympy import I, Matrix, eye, zeros, symbols, expand, Rational
n,dim=4,16
def annihilator(j):
    c=zeros(dim)
    for b in range(dim):
        if b>>j&1:
            c[b^(1<<j),b]=(-1)**((b&((1<<j)-1)).bit_count())
    return c
a=[annihilator(j) for j in range(n)]
X=I*a[0]*a[1]; Y=a[1]*a[2]
assert X*Y==Y*X
s,z,w=symbols('s z w',real=True)
b=[Rational(1),Rational(4),Rational(9),Rational(1)]
def diag_mass(f):
    entries=[]
    for q in range(dim):
        v=1
        for j in range(n):
            if not (q>>j)&1:
                v*=f[j]
        entries.append(v)
    return Matrix.diag(*entries)
M0=diag_mass(b); Ms=diag_mass([b[0]+s,b[1],b[2]+s,b[3]])
R=M0.applyfunc(lambda v:v**Rational(1,2))
inv=R.inv()
Z=z*X+w*Y
def e2(a):
    return eye(dim)+a+a*a/2
B=inv*Z*R
Pm=inv*Ms*inv
literal=(inv*e2(Z)*Ms*e2(Z.H)*inv).applyfunc(expand)
factor=(e2(B)*Pm*e2(B.H)).applyfunc(expand)
assert literal==factor
coeff=literal.applyfunc(lambda e:e.coeff(z,1).coeff(s,1).coeff(w,0))
first_mass=Pm.applyfunc(lambda e:expand(e).coeff(s,1))
Xd=inv*X*R
assert coeff==Xd*first_mass+first_mass*Xd.H
assert coeff!=zeros(dim)
pure_contact=literal.applyfunc(lambda e:e.coeff(z,2).coeff(s,0).coeff(w,0))
assert pure_contact==Xd*Xd.H and pure_contact!=zeros(dim)
assert literal==literal.H
print('PASS: exact 16-state Fock relative equality, nonzero mixed scalar/pair and pair cross contacts')
