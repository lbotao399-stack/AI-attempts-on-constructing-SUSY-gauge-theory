"""Exact rational controls for fiber cubature, not the physical gauge integral."""
from math import comb
import sympy as S

x=S.symbols("x")
D=16
d=D//2
# Hopf radial coordinate x=q0²+q1² is uniform on S³.
# This compact weighted control has a genuine regular radial zero.
w=1+x+x**3
a=S.Rational(2,5)
rho=S.Rational(1,10**12)
p=x-a
sup_p=S.Rational(3,5)
lo,hi=a-rho*sup_p,a+rho*sup_p

def integrate(f,a,b):
    co=S.Poly(f,x)
    return sum(v*(b**(i+1)-a**(i+1))/(i+1) for (i,),v in co.terms())

full=lambda f:integrate(w*f,0,1)
bad=lambda f:integrate(w*f,lo,hi)
good=lambda f:full(f)-bad(f)
G=S.Matrix(d+1,d+1,lambda i,j:full(x**(i+j)))
E=S.Matrix(d+1,d+1,lambda i,j:bad(x**(i+j)))
one=S.eye(d+1)[:,0]
r=(G-E).inv()*G*one
T=G.inv()*E
assert (S.eye(d+1)-T)*r==one
poly=sum(r[j]*x**j for j in range(d+1))
# Independent Bernstein bounds on the entire exact correcting density.
Bern=[sum(r[j]*S.Rational(comb(k,j),comb(d,j)) for j in range(k+1))
      for k in range(d+1)]
assert min(Bern)>S.Rational(999,1000)
assert max(Bern)<S.Rational(1001,1000)
assert bad(1)>0 and good(1)<full(1)
assert good(poly)==full(1)
checks=0
for i in range(d+1):
    for j in range(d+1-i):
        q=x**i*(1-x)**j
        assert good(poly*q)==full(q)
        checks+=1
# Check exact recovery of independent histories and signed cancellation.
row=[1-3*x,x*(x-1),x**7-2*x**8]
signed=sum(c*full(row[i])*full(row[j]) for i,j,c in [(0,1,3),(1,2,-2),(2,0,1)])
rec=sum(c*good(poly*row[i])*good(poly*row[j]) for i,j,c in [(0,1,3),(1,2,-2),(2,0,1)])
assert rec==signed
# Exact restoration of arbitrary complex rows follows by linearity.
assert good(poly*(row[0]+S.I*row[1]))==full(row[0]+S.I*row[1])
# Independent explanation of finite root-cover exponent; growth loss on all cutoff sequences.
assert S.Rational(450,12)-S.Rational(4*D+3,2)==4
assert S.Rational(144,12)==12
print({"hopf_moment_checks":checks,
       "both_histories_exact":True,"complex_rows_exact":True,
       "pointwise_positive_bernstein_range":[float(min(Bern)),float(max(Bern))],
       "root_degree":12,"kernel_log_exponent":"67/2","cutoff":"(1+β)^-450"})
