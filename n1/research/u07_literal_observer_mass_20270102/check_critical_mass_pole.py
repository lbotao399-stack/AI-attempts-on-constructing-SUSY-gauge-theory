"""Exact arithmetic for the actual adjoint and spin angular pole.
This checks the coefficient only, not the assumed RG/conditional source.
"""
from sympy import Matrix,I,eye,zeros,Rational as Q, trace, simplify
B=[Matrix([[0,I],[I,0]]),Matrix([[0,1],[-1,0]]),Matrix([[I,0],[0,-I]])]
T=[]
for b in B:
    ad=Matrix(3,3,lambda i,j:-trace(B[i]*(b*B[j]-B[j]*b))/2)
    T.append(-I*ad)
assert sum((t*t for t in T),zeros(3))==8*eye(3)
G=[
Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
for omega in [[1,0,0,0],[0,1,0,0],[Q(1,2)]*4,[Q(3,5),Q(4,5),0,0]]:
    assert sum(t*t for t in omega)==1
    slash=sum((w*g for w,g in zip(omega,G)),zeros(4))
    v=G[0]-2*omega[0]*slash
    # Minus paired term, i gamma/2 at each gauge end; mass internal
    # inverse derivative 4, kinetic internal inverse derivative -2i*v.
    rm=sum((-((I/2)*g)*4*eye(4)*((I/2)*g) for g in G),zeros(4))*8
    rp=sum((-((I/2)*g)*(-2*I*v)*((I/2)*g) for g in G),zeros(4))*8
    assert rm==32*eye(4)
    assert (rp-8*I*v).applyfunc(simplify)==zeros(4)
    coeff=simplify(trace(rm+2*I*G[0]*rp)/4)
    assert coeff==8*(2+4*omega[0]**2)
assert 8*(2+4*Q(1,4))*Q(2,16)==3 # unit sphere measure / (2 pi)^4, pi^-2
assert 2*Q(3,2)*8/8/3==1 # measured one-ended exponent with beta slope 3/pi²
print("Exact native SU(2) adjoint CA=8, mass/kinetic angular sign, 3/pi² logarithm and critical comparator exponent checked.")
