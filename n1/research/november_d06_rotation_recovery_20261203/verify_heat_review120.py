"""R120 independent exact tests; the analytic Hilbert space and Wilson estimates are not claimed program-proved."""
from fractions import Fraction as Q
from math import factorial, comb
from itertools import product
import sympy as S

# 1. Exact complex-power midpoint coefficient arithmetic in log 2 units:
# k_j=2^-j and F_j=2j log 2, so every normalized Taylor coefficient is rational.
d=5
k=S.diag(*[S.Rational(1,2)**j for j in range(d)])
H=S.diag(*[2*j for j in range(d)])
a=S.Matrix(d,d,lambda i,j:(i+2*j+1)*(-1)**(i+j) if abs(i-j)<=2 else 0)
b=S.Matrix(d,d,lambda i,j:2-i+3*j if abs(i-j)<=1 else 0)
P=S.diag(1,0,1,0,1)
a0=a
circle=0;wrong=0
for m in range(15):
    C=k*a0*b*k.inv()/factorial(m)
    for i,j in product(range(d),repeat=2):
        t=k[i,i]/k[j,j]*sum(a[i,h]*b[h,j]*S.Rational((2*(i-h))**m,factorial(m)) for h in range(d))
        assert C[i,j]==t
        assert C.T[j,i]==t
        circle+=2
    # Keeping physical ends is not equivalent to inserting a projection between two raw factors.
    if P*C*P != P*k*a0*P*b*k.inv()*P/factorial(m): wrong+=1
    a0=H*a0-a0*H
assert wrong>0

# 2. Rescaled strip-disk inverse z(w_* x)=4 atan(x/(2-x))/pi.
# Use coefficients with pi factored out exactly. All inverse/Taylor-triangle
# checks below are rational, not evaluations of transcendental constants.
N=42
def mul(a,b):
    c=[Q(0)]*(N+1)
    for i,v in enumerate(a):
        if v:
            for j in range(min(len(b),N+1-i)):
                c[i+j]+=v*b[j]
    return c
def add(a,b,c=Q(1)):return [v+c*w for v,w in zip(a,b)]
one=[Q(1)]+[Q(0)]*N
u=[Q(0)]+[Q(1,2**n) for n in range(1,N+1)]
p=one[:]; z=[Q(0)]*(N+1)
for j in range(1,N+1):
    p=mul(p,u)
    if j%2:z=add(z,p,Q(4*(-1)**((j-1)//2),j))
r=[Q(1),Q(1)]
for n in range(2,N):r.append(r[-1]-r[-2]/2)
assert all(z[n]==2*r[n-1]/n for n in range(1,N+1))
# independent inverse derivative from implicit derivative of atan(u)
up=[(n+1)*u[n+1] for n in range(N)]+[Q(0)]
zp=[(n+1)*z[n+1] for n in range(N)]+[Q(0)]
assert mul(zp,add(one,mul(u,u)))[:N]==[4*v for v in up[:N]]
powz=[one]
for m in range(1,N+1):powz.append(mul(powz[-1],z))
# derivative of exp(t z) equals t z' exp(t z); coefficient of t^m.
triangle=0
for m in range(1,N+1):
    assert all(powz[m][n]==0 for n in range(m))
    right=mul(zp,powz[m-1])
    for n in range(1,N+1):
        assert n*powz[m][n]==m*right[n-1]
        triangle+=1
assert Q(2)*(Q(1,3)+Q(1,81))>Q(15,22)
assert 8*Q(11,10)/2*(Q(2,3)+Q(2,81))>3

# 3. Actual SU(2) quaternion shifts on a matrix-valued contracted word:
# check arbitrary ordered doubly/triply repeated edge finite differences,
# without substituting a product of independent traces or reversing order.
def qp(a,b):
    w,x,y,z=a; u,v,s,t=b
    return (w*u-x*v-y*s-z*t,w*v+x*u+y*t-z*s,w*s-x*t+y*u+z*v,w*t+x*s-y*v+z*u)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
I=(Q(1),Q(0),Q(0),Q(0))
G=[(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(7,25),0,0,Q(24,25))]
def val(U):
    U,V=U
    return qp(qp(qp(U,V),qi(U)),qp(V,U))
def apply(u,e,h):
    g=list(u);g[e]=qp(qi(h),g[e]);return tuple(g)
def diff(f,e,h):return lambda u:tuple(a-b for a,b in zip(f(u),f(apply(u,e,h))))
ordered=0;revbad=0
for n in (2,3,4):
 for es in product(range(2),repeat=n):
    hs=[G[(j+e)%3] for j,e in enumerate(es)]
    f=val
    for e,h in zip(es,hs):f=diff(f,e,h)
    U=(G[0],G[2]);target=f(U)
    sums=[Q(0)]*4;bad=[Q(0)]*4
    for bits in product((0,1),repeat=n):
        uv=U;rev=U
        for i in reversed(range(n)):
            if bits[i]:uv=apply(uv,es[i],hs[i])
        for i in range(n):
            if bits[i]:rev=apply(rev,es[i],hs[i])
        for k,w in enumerate(val(uv)):sums[k]+=(-1)**sum(bits)*w
        for k,w in enumerate(val(rev)):bad[k]+=(-1)**sum(bits)*w
    assert tuple(sums)==target
    revbad+=tuple(bad)!=target
    ordered+=4
assert revbad>0
print(f"PASS {circle} exact original-placement-shaped midpoint coefficient/adjoint fixtures, {wrong} improper middle-projection countercontrols; {N} strip inverse coefficients and {triangle} triangular exponential identities; {ordered} genuine SU(2) ordered finite-difference entries, {revbad} reversal countercontrols; explicit 1.1 beta price.")

# Optional replay from the native lake audit directory:
# python3 -I -B /.../verify_heat_review120.py --emit-lean | sed -n '/^-- BEGIN LEAN$/,$p' | lake env lean -t0 -DwarningAsError=true --stdin
# To emit a clean input stream, use --emit-lean and pipe only the material after
# the marker shown below (the preceding PASS line is a Python receipt).
import sys
if "--emit-lean" in sys.argv:
    print("""-- BEGIN LEAN
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace D06R120HeatStripReview
theorem squared_window : 3 < 8*(11/10:ℝ)*(Real.log 2/2) := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 41/40)
  have h₂ : (41/40:ℝ)^28 < 2 := by norm_num
  have h₃ := Real.log_lt_log (by positivity : (0:ℝ) < (41/40:ℝ)^28) h₂
  rw [Real.log_pow] at h₃
  norm_num at h₁ h₃ ⊢
  linarith
theorem inverse_den (x : ℝ) :
    (2-x)^2+x^2 = 4*(1-x+x^2/2) := by ring
theorem disk_target (q : ℝ) (hq : q^2=2) :
    (q/2)^2=1/2 := by nlinarith
#print axioms squared_window
#print axioms inverse_den
#print axioms disk_target
end D06R120HeatStripReview""")
