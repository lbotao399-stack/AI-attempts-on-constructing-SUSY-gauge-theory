# Free Wilson kernel (rho=1, r=1) and half overlap D=(1+H0 S^{-1})/2, per momentum, d=4.
# Checks: (i) S0^2-1 = sum_{i!=j}(1-c_i)(1-c_j) >= 0; (ii) |d|^2=(1+a/S0)/2; (iii) L = 2 S0 |d|^2 + 1 - S0 (exact);
# (iv) series of L/|d|^2 at p->0; (v) sup over |d|<=t of S0 and of L/|d|^2 (numerical grid).
import sympy as sp, numpy as np
p=sp.symbols('p1:5',real=True); c=[sp.cos(x) for x in p]; s=[sp.sin(x) for x in p]
w=sum(1-ci for ci in c); a=w-1; b=sum(si**2 for si in s)
S2=a**2+b
E0=sum((1-c[i])*(1-c[j]) for i in range(4) for j in range(4) if i!=j)
print("(i)  S0^2-1-E0 =",sp.simplify(sp.expand(S2-1-E0).rewrite(sp.cos)))
S0=sp.sqrt(S2)
# 2d = 1 + (a + i gamma.s)/S0 ; |d|^2 on eigenvector of gamma.s/|s| with eigenvalue +-1:
g=sp.symbols('g',real=True)  # g=|s|
dd=((1+a/S0)**2+b/S0**2)/4
print("(ii) |d|^2-(1+a/S0)/2 =",sp.simplify(dd-(1+a/S0)/2))
print("(iii) L-(2 S0|d|^2+1-S0) =",sp.simplify(w-(2*S0*(1+a/S0)/2+1-S0)))
# (iv) series along a ray
r=sp.symbols('r',positive=True); n=sp.symbols('n1:5',real=True)
ray={p[i]:r*n[i] for i in range(4)}
L_r=w.subs(ray); d2_r=((1+a/S0)/2).subs(ray)
ser=sp.series(sp.simplify(L_r/d2_r),r,0,4).removeO()
c2=sp.expand(ser).coeff(r,2); c0=sp.expand(ser).coeff(r,0)
nn=sum(x**2 for x in n)
print("(iv) L/|d|^2 = c0 + c2 r^2 + O(r^3), c0 =",sp.simplify(c0.subs(n[3]**2,1-n[0]**2-n[1]**2-n[2]**2)),"; c2 - [sum n^4 - 1](n unit) =",sp.simplify((c2-(sum(x**4 for x in n)-nn**2)).subs(n[3],sp.sqrt(1-n[0]**2-n[1]**2-n[2]**2))))
sS=sp.series(sp.sqrt(S2.subs(ray)),r,0,6).removeO()
print("     S0-1 along ray to r^4:",sp.factor(sp.simplify(sS-1)))
# (v) numerical sup over Brillouin zone with |d|<=t
rng=np.random.default_rng(1)
def sym(P):
    C=np.cos(P); W=(1-C).sum(0); A=W-1; B=(np.sin(P)**2).sum(0); S=np.sqrt(A*A+B); return W,S,(1+A/S)/2
W,S,D2=sym(rng.uniform(-np.pi,np.pi,(4,4_000_000)))
print("(v) global BZ sample: max S0 =",S.max()," max L/|d|^2 =",(W/D2).max())
for t in [0.05,0.1,0.2,0.3]:
    W,S,D2=sym(rng.uniform(-3*t,3*t,(4,4_000_000)))
    m=D2<=t*t
    print(f"(v) t={t}: n={m.sum():7d}  max S0={S[m].max():.6f}  max(S0-1)/t^4={((S[m]-1)/t**4).max():.4f}  max L/|d|^2={(W[m]/D2[m]).max():.5f}  min L/|d|^2={(W[m]/D2[m]).min():.5f}")
