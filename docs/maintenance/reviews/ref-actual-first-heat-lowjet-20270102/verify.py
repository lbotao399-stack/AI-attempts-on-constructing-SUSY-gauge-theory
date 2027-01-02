"""Exact finite checks of one correlated Gaussian quadratic and grade bookkeeping."""
import itertools
import random
import sympy as S

rng=random.Random(1202)
def mat(n,m):
    return S.Matrix(n,m,[rng.randrange(-3,4) for _ in range(n*m)])
checks=0
for _ in range(20):
    n,m,d=4,3,6
    J=mat(d,n); A_a=mat(n,m); T_b=mat(d,m); A=J*A_a+T_b
    T=mat(n,n); G=T*T.T+S.eye(n)
    V=mat(d,d); Q=V+V.T
    b=mat(m,1); mu=A*b
    # Draw n independent exact Rademacher signs with identity covariance and use
    # a factor of G with one extra independent coordinate per identity entry.
    L=T.row_join(S.eye(n))
    g=S.Rational(2,7)
    actual=0
    for signs in itertools.product((-1,1),repeat=2*n):
        a=mu+g*J*L*S.Matrix(signs)
        actual+=(a.T*Q*a)[0]/2
    actual/=2**(2*n)
    expected=(mu.T*Q*mu)[0]/2+g*g*S.trace(J.T*Q*J*G)/2
    assert actual==expected
    checks+=1

x=S.symbols('x')
q2,q3,q4,a1,a2,b=S.symbols('q2 q3 q4 a1 a2 b')
heat=q2*x**2+q3*x**3+q4*x**4
optional=S.series(S.exp(heat)-1,x,0,5).removeO().expand()
assert optional.coeff(x,2)==q2
assert optional.coeff(x,3)==q3
assert (optional*(a1*x+a2*x*x)).expand().coeff(x,2)==0
assert (optional*optional).expand().coeff(x,3)==0
# A scalar positive heat exponent times a negative gauge exponent gives beta-alpha.
beta,alpha,u=S.symbols('beta alpha u')
assert S.expand(-beta*u+alpha*u)==S.expand(-(beta-alpha)*u)
print(f'PASS {checks} exact correlated quadratic expectations, grade and reset sign checks')

# Actual symmetrized own-window column covariance and transpose-column mean
# (a different expression from using symmetrized covariance for the mean).
checks2=0
for _ in range(12):
    n,m=4,2
    T=mat(n,n); F=10*S.eye(n)+T*T.T
    Finv=F.inv(); R=S.zeros(n,n)
    for i in range(n):
        patch=sorted({i,(i+1)%n,(i+2)%n})
        q=F.extract(patch,patch).inv()[:,patch.index(i)]
        for j,v in zip(patch,q): R[j,i]=v
    E=F*R-S.eye(n)
    for i in range(n):
        for j in {i,(i+1)%n,(i+2)%n}: assert E[j,i]==0
    assert R-Finv==Finv*E
    Ja=mat(n,m); Ji=mat(n,m)
    mR=-R.T*Ja; mi=-Finv*Ji
    assert mR-mi==-(R.T-Finv)*Ja-Finv*(Ja-Ji)
    C=(R+R.T)/2
    Q=mat(n,n); Q=Q+Q.T
    b=mat(m,1); g=S.Rational(1,11)
    direct=((mR*b).T*Q*(mR*b))[0]/2+g*g*S.trace(Q*C)/2 - (((mi*b).T*Q*(mi*b))[0]/2+g*g*S.trace(Q*Finv)/2)
    delta=mR-mi
    telescoped=(b.T*(delta.T*Q*mR+mi.T*Q*delta)*b)[0]/2+g*g*S.trace(Q*(C-Finv))/2
    assert direct==telescoped
    checks2+=1
print(f'PASS {checks2} exact own-window covariance/mean and quadratic telescope checks')
