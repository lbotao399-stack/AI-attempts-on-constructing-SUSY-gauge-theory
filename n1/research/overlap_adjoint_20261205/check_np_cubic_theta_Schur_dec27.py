"""Exact finite Gram phase and Schur regression, no interacting correlations."""
import sympy as s
I=s.I
G=s.Matrix([[7,2+3*I],[2-3*I,9]])
u=s.Matrix([3-2*I,5+I])
assert G.det()>0
S0=s.expand(G[1,1]-G[1,0]*G[0,1]/G[0,0])
N0=s.expand(u[1]-G[1,0]*u[0]/G[0,0])
c0=G.inv()*u
rows=0
for z in [s.S.One,I,-s.S.One,-I,(3+4*I)/5,(5+12*I)/13]:
    z=s.expand(z)
    assert s.simplify(z*s.conjugate(z))==1
    # z = exp(i theta/4), charges b,u = -1 and t = +3.
    d=s.diag(1/z,z**3)
    g=s.simplify(d.conjugate().T*G*d)
    v=s.simplify((1/z)*d.conjugate().T*u)
    S=s.simplify(g[1,1]-g[1,0]*g[0,1]/g[0,0])
    N=s.simplify(v[1]-g[1,0]*v[0]/g[0,0])
    c=s.simplify(g.inv()*v)
    assert s.simplify(S-S0)==0
    assert s.simplify(N-N0*z**(-4))==0
    assert s.simplify(c[0]-c0[0])==0
    assert s.simplify(c[1]-c0[1]*z**(-4))==0
    rows+=4
    if s.simplify(z**8-1)!=0:
      assert s.simplify(N-N0*z**4)!=0
print("PASS",rows,"exact phase/Schur assertions, opposite-charge phase mutant rejected")
