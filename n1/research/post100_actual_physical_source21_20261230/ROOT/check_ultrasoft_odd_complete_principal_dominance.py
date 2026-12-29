import sympy as S
from itertools import combinations
from random import Random
rng=Random(4314)
checks=0
for r in range(1,5):
 for trial in range(14):
    m=S.Rational(rng.randrange(1,4),7)
    ts=[S.Rational(rng.randrange(0,10),11) for i in range(r)]
    T=S.zeros(2*r)
    T[:r,r:]=S.diag(*ts); T[r:,:r]=-S.diag(*ts)
    K=(m*S.eye(2*r)+T).inv()
    chosen=[i for i,t in enumerate(ts) if t<=m*2]
    E=S.diag(*[int(i%r in chosen) for i in range(2*r)])
    R=E*(K+K.T)*E/2
    p=rng.randrange(1,r+2); q=rng.randrange(1,r+2)
    V=S.diag(S.Matrix(p,r,[S.Rational(rng.randrange(-4,5),3) for _ in range(p*r)]),S.Matrix(q,r,[S.Rational(rng.randrange(-4,5),3) for _ in range(q*r)]))
    H=V*K*V.T; A=V*R*V.T
    assert ((H+H.T)/2-A).is_positive_semidefinite
    # Reduced per-pair blocks; the full canonical doubled H is H⊗I₂.
    for d in range(1,min(4,p+q)+1,2):
      eA=0; eH=0
      for I in combinations(range(p+q),d):
        a=A.extract(I,I).det(); h=H.extract(I,I).det()
        assert h>=a>=0
        eA+=a; eH+=h; checks+=1
      assert eA>=0 and eH>=eA;checks+=1
    checks+=1
print(f'PASS: {checks} exact rational paired-principal odd detector coefficient checks')
