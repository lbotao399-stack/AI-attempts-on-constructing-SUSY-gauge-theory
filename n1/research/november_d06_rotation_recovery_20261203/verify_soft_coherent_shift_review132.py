"""Independent exact tests: convex log-likelihood secant and actual shifted
conditional residual. Finite fixtures are not the native continuum law.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random
here=Path(__file__).resolve().parent
pins={
 'soft_fisher132.md':('r132_research','ef585ed6870a3008441a9dbddedc8f13250d67b9'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626')}
def gitsha(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,sha) in pins.items():
 assert any(p.is_file() and gitsha(p.read_bytes())==sha for p in (here/name,here.parent/folder/name)),name
# Globally semiconvex h=convex quartic-quadratic + affine - K*s^2/2.
# All tests are exact; negative and positive t, nonintegral Renyi exponent.
nsec=0
for a,b,c,K,t,q in product((F(0),F(1,3),F(5,4)),(F(0),F(7,9)),(-F(5,7),F(2)),(F(1,5),F(3)),(-F(4,3),F(0),F(7,6)),(F(1),F(5,3),F(4),F(17,4))):
 h=lambda s:a*s**4+b*s*s+c*s-K*s*s/2
 assert q*(h(t)-h(0))<=h(q*t)-h(0)+K*q*(q-1)*t*t/2
 nsec+=1

rng=Random(13277)
ncond=ninterp=nmass=0
for _ in range(100):
 # Literal positive distribution on (B, C, frozen additional O, hidden inner).
 # T fixes C,O,hidden; shifted B index depends on C,O but not any free field.
 B=range(7); C=range(3); O=range(2); H=range(2)
 keys=list(product(B,C,O,H))
 n={k:rng.randrange(1,40) for k in keys}; z=sum(n.values())
 p={k:F(v,z) for k,v in n.items()}
 shifts={(c,o):rng.randrange(1,len(B)) for c in C for o in O}
 def T(k,sgn=1):
  b,c,o,h=k
  return ((b+sgn*shifts[c,o])%len(B),c,o,h)
 def ratio(k,sgn):return p[T(k,sgn)]/p[k]
 def E(fun,cond=lambda k:True):
  return sum(p[k]*fun(k) for k in keys if cond(k))/sum(p[k] for k in keys if cond(k))
 # F independent of B, but its marginal given B may vary.
 source={(c,o,h):F(rng.randrange(-8,10)) for c,o,h in product(C,O,H)}
 f={b:E(lambda k:source[k[1:]],lambda k:k[0]==b) for b in B}
 g={c:E(lambda k:f[k[0]],lambda k:k[1]==c) for c in C}
 r=lambda k:f[k[0]]-g[k[1]]
 for c,o in product(C,O):
  cond=lambda k:k[1]==c and k[2]==o
  assert E(lambda k:ratio(k,1),cond)==1 == E(lambda k:ratio(k,-1),cond)
  assert E(lambda k:r(T(k))**2,cond)==E(lambda k:ratio(k,-1)*r(k)**2,cond)
  # Correct pushforward is generally NOT the forward likelihood.
  ncond+=1
 ell=E(lambda k:r(k)**2)
 D=E(lambda k:(f[T(k)[0]]-f[k[0]])**2)
 tilt=E(lambda k:ratio(k,-1)*r(k)**2)
 assert D<=2*ell+2*tilt
 e=E(lambda k:f[k[0]]**2)
 assert e>0
 risk=sum(p[k]*f[k[0]]**2/e*(1-f[T(k)[0]]/f[k[0]])**2 for k in keys if f[k[0]])
 assert risk<=D/e
 for q,theta,den in ((4,F(1,2),4),(6,F(1,4),12),(8,F(1,6),24)):
  # Exponents exactly encode L^{2q/(q-1)} interpolation using p=q.
  assert theta==1/(F(q)*(1-F(2,q)))
  exp_a=F(den,q); exp_b=den*(1-theta); exp_c=den*2*theta/q
  assert all(x.denominator==1 for x in (exp_a,exp_b,exp_c))
  assert tilt**den<=E(lambda k:ratio(k,-1)**q)**int(exp_a)*ell**int(exp_b)*E(lambda k:abs(r(k))**q)**int(exp_c)
  ninterp+=1
 # Masswise bounds using theta=1/2 but arbitrary six quadrature coefficients;
 # no higher moment across mass is required in the Hölder product.
 masses=range(6)
 ws=[rng.randrange(1,10) for i in masses]; ws=[F(w,sum(ws)) for w in ws]
 aa=[F(rng.randrange(0,8),3) for i in masses]
 bb=[F(rng.randrange(0,50),7) for i in masses]
 assert sum(w*a*b for w,a,b in zip(ws,aa,bb))**2<=sum(w*a*a for w,a in zip(ws,aa))*sum(w*b*b for w,b in zip(ws,bb))
 nmass+=1

# True 3D even torus: μ-parallel links selected by ν parity. Every complete
# μν face has one selected μ-link; reference in two spatial axes ≠ μ uses none.
nfaces=0
for N in (4,6,8):
 def plus(x,i):
  y=list(x);y[i]=(y[i]+1)%N
  return tuple(y)
 for mu,nu in ((0,1),(0,2),(1,0),(1,2),(2,0),(2,1)):
  for x in product(range(N),repeat=3):
   selected=lambda e:e[1]==mu and e[0][nu]%2==0
   target=((x,mu),(plus(x,mu),nu),(plus(x,nu),mu),(x,nu))
   assert sum(map(selected,target))==1
   a,b=[i for i in range(3) if i!=mu]
   ref=((x,a),(plus(x,a),b),(plus(x,b),a),(x,b))
   assert sum(map(selected,ref))==0
   nfaces+=1
print('PASS',len(pins),'source pins;',nsec,'exact semiconvex secants;',ncond,
      'frozen-adaptive inverse-likelihood checks;',ninterp,'exact residual interpolation checks;',
      nmass,'mass Hölder checks;',nfaces,'native even-torus target/reference face counts')
