import sympy as s
a,b,c,d=s.symbols('a b c d',real=True)
z=a+s.I*b;w=c+s.I*d
U=s.Matrix([[z,w],[-s.conjugate(w),s.conjugate(z)]])
T=[s.Matrix([[0,s.I],[s.I,0]]),s.Matrix([[0,1],[-1,0]]),s.Matrix([[s.I,0],[0,-s.I]])]
# literal actual colorCoeff: -1/2 ReTr(T_i A)
O=s.Matrix(3,3,lambda i,j:s.expand(-s.re(s.trace(T[i]*U*T[j]*U.conjugate().T))/2))
assert s.expand(O.det()-(a*a+b*b+c*c+d*d)**3)==0
for i in range(3):
    for j in range(3):
        assert s.expand((O.T*O)[i,j]-(a*a+b*b+c*c+d*d)**2*int(i==j))==0
assert T[0]*T[1]-T[1]*T[0]==-2*T[2]
print("PASS exact symbolic determinant and orthogonality for literal native i-Pauli adjoint; orientation +1 at unit norm.")
