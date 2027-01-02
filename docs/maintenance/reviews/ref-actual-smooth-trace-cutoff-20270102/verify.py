import sympy as s
x=s.symbols('x')
for n in range(101):
    U=s.chebyshevu(n,x)
    assert U.subs(x,1)==n+1
    assert s.diff(U,x).subs(x,1)==s.Rational(n*(n+1)*(n+2),3)
    assert s.expand(U.subs(x,-x)-(-1)**n*U)==0
print("PASS exact endpoint, derivative and parity identities for U_n, n=0..100")
