"""Independent endpoint and finite-width envelopes; rational lower/upper nodes bracket the genuine grid."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
here=Path(__file__).resolve().parent
for fold,n,h in [('r117_research','reverse117.md','a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a'),
 ('r117_research','reverse_review117.md','b30f84ebccb066d9ec0b65a9ed70d610fba2ed6c'),
 ('r125_research','fsum125.md','3574ea0e2fa377bf45cc2790413b03ce811d15f9'),
 ('r126_research','transverse126.md','52d875857ae6831d2d89666d80f4e6a7a3fdc942')]:
 p=here/n
 if not p.is_file():p=here.parent/fold/n
 b=p.read_bytes(); assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
def K(q,x,N):
 if q==1:return F(2*N if x==0 else 0)
 return (1-q**N)*(1-q*q)*(4-x)/(((1-q)**2+q*x)*(1+q)**2)
nfull=nwin=0
for N in (4,6,8,12,20,30,52,88,128):
 for q in (F(0),F(1,7),F(1,2),F(4,5),1-F(1,N),1-F(1,4*N),1-F(1,N*N), F(1)):
  # All-root average of (rho(v)-rho(pi)), by exact cyclic character orthogonality.
  full=-sum((-1)**j*(q**(j-1)+q**(N-j-1)) for j in range(1,N))
  assert full==2*(1+q**(N-1))/(1+q) and 1<=full<=2
  nfull+=1
  lo=hi=K(q,F(0),N)
  for n in range(N//4+1):
   if n:
    # 16(l/N)^2 <= 4sin²(pi l/N) <= min(2,40(l/N)^2), pi²<10.
    raw=F(n*n,N*N)
    lo+=2*K(q,min(F(2),40*raw),N)
    hi+=2*K(q,16*raw,N)
   w=F(2*n+1,N)
   target=min(F(1),w/(1-q)) if q!=1 else F(1)
   assert target/8 <= lo/N <= hi/N <= 8*target
   nwin+=1
print(f'PASS 4 original source pins, {nfull} exact full-grid thermal identities incl q=0,1; {nwin} physical soft-bin window brackets from rational trigonometric enclosures, with Ng below/above one.')
