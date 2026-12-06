from fractions import Fraction as F
from itertools import product

n_mass=n_hs=n_spec=n_density=0
for c in product(range(1,4),repeat=4):
  for x in (F(1,2),F(3,4),F(1),F(5,4),F(3,2)):
    z=sum(c[d]*x**d for d in range(4))
    p=[c[d]*x**d/z for d in range(4)]
    e=sum(d*p[d] for d in range(4))
    v=sum((d-e)**2*p[d] for d in range(4))
    q=e/x; qdot=(v-e)/x**2
    H=qdot+q/x
    assert H==v/x**2 and H>=0
    assert q+x*qdot==x*H
    n_mass+=1
for u,v in product(range(-8,9),repeat=2):
  assert 2*abs(u*v)<=u*u+v*v;n_hs+=1
# Real even Fourier form on a 4-cycle, eigenvalues (A,B,C,B), exactly rational.
for A,B,C in product(range(5),repeat=3):
  K=((A+2*B+C)/F(4),(A-C)/F(4),(A-2*B+C)/F(4),(A-C)/F(4))
  for f in product(range(-1,2),repeat=4):
    quadratic=sum(f[i]*f[j]*K[(i-j)%4] for i,j in product(range(4),repeat=2))
    expected=(A*sum(f)**2+C*(f[0]-f[1]+f[2]-f[3])**2+2*B*((f[0]-f[2])**2+(f[1]-f[3])**2))/F(4)
    assert quadratic==expected
    assert 0<=quadratic<=max(A,B,C)*sum(v*v for v in f)
    n_spec+=1
# Density ratio comparison and conditional projection at a fixed two-fiber split.
for w in product(range(1,4),repeat=4):
  mu=[F(t,sum(w)) for t in w]
  for v in ((1,1,1,1),(1,2,1,2),(3,1,2,1),(2,3,1,3)):
    nu=[F(t,sum(v)) for t in v]
    c=max(nu[i]/mu[i] for i in range(4))
    for x in product(range(-1,2),repeat=4):
      m=sum(mu[i]*x[i] for i in range(4))
      n=sum(nu[i]*x[i] for i in range(4))
      u=sum(mu[i]*(x[i]-m)**2 for i in range(4))
      z=sum(nu[i]*(x[i]-n)**2 for i in range(4))
      assert z<=sum(nu[i]*(x[i]-m)**2 for i in range(4))<=c*u
      g=[sum(nu[j]*x[j] for j in range(2*(i//2),2*(i//2)+2))/sum(nu[j] for j in range(2*(i//2),2*(i//2)+2)) for i in range(4)]
      assert sum(nu[i]*(g[i]-n)**2 for i in range(4))<=z
      n_density+=1
print('PASS',n_mass,n_hs,n_spec,n_density,'mass/Hilbert-Schmidt/spectral/conditional variance checks')
