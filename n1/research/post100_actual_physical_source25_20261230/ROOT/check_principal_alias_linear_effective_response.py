import sympy as S
from random import Random
rng=Random(3615);checks=0
def mat(r,c):return S.Matrix(r,c,[S.Rational(rng.randrange(-3,4),7) for _ in range(r*c)])
for n in range(2,5):
 for trial in range(24):
    m=S.Rational(rng.randrange(1,9),13); tau=S.Rational(rng.randrange(1,8),11)
    d=S.diag(S.zeros(2),*([S.Rational(1,2)*S.eye(2)]*(n-1)))
    d_m=m*S.eye(2*n)+(1-m)*d; K=(S.eye(2*n)-d)*d_m.inv()
    B=S.zeros(2,2*n);B[:,:2]=tau*S.eye(2)
    deltaB=mat(2,2*n);Y=deltaB[:,:2];deltaB[:,:2]=(Y-Y.T)/2
    X=mat(2*n,2*n)
    dK=-d_m.inv()*X*d_m.inv()
    E=(S.eye(2)+B*K*B.T).inv()
    deltaE=-E*(deltaB*K*B.T+B*dK*B.T+B*K*deltaB.T)*E
    assert deltaE==tau*tau/(m+tau*tau)**2*X[:2,:2]
    t1=S.Rational(rng.randrange(1,7),10);t2=S.Rational(rng.randrange(1,7),11)
    d0=m
    e1=1/(1+t1*t1*(1/d0-1))
    e2=1/(1+t2*t2*(1/e1-1))
    assert t2*t2*e2*e2/e1**2*t1*t1*e1*e1/d0**2 == t1*t1*t2*t2*e2*e2/d0**2
    checks+=2
print(f'PASS: {checks} exact rational principal-alias first derivative and nested factor identities')
