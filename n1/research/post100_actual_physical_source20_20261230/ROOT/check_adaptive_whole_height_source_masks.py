import sympy as S
from random import Random
rng=Random(20261230)
def mix(n,i,j,t):
    Q=S.eye(n); c=S.Rational(1-t*t,1+t*t); s=S.Rational(2*t,1+t*t)
    Q[i,i]=Q[j,j]=c; Q[i,j]=-s; Q[j,i]=s
    return Q
def norm2(M):
    return sum(z*z for z in M)
checks=0
# Exact projected source masks, not a claim about Wilson distribution.
for n in [8,10,12]:
  for trial in range(20):
    U=S.eye(n)
    for _ in range(7):
      i,j=rng.sample(range(n),2); U=U*mix(n,i,j,rng.randrange(1,4))
    heights=[U[:,i:i+2]*U[:,i:i+2].T for i in range(0,n,2)]
    low=heights[:rng.randrange(1,len(heights)+1)]
    E=sum(low,S.zeros(n)); h=S.Rational(rng.randrange(1,8),10)
    sites=[list(range(i,i+2)) for i in range(0,n,2)]
    def mask(P):
      ids=[i for group in sites if sum(P[j,j] for j in group)>h for i in group]
      return S.diag(*[int(i in ids) for i in range(n)]),len(ids)//2
    F=S.Matrix(2,n,[rng.randrange(-3,4) for _ in range(2*n)])
    col2=max(sum(F[i,j]**2 for i in range(2) for j in group) for group in sites)
    for per in [False,True]:
      rows=[]; count=0
      for P in low:
        M,k=mask(P) if per else mask(E)
        rows.append(F*M*P); count+=(k if per else 0)
      if not per: _,count=mask(E)
      assert count*h<=E.trace()
      assert sum(norm2(z) for z in rows)<=col2*count
      for i,z in enumerate(rows):
        assert z*low[i]==z
        for j,w in enumerate(rows):
          if i!=j: assert z*w.T==S.zeros(2)
      checks+=2+len(rows)**2
print(f'PASS: {checks} exact rational adaptive height-mask leverage/Bessel checks')
