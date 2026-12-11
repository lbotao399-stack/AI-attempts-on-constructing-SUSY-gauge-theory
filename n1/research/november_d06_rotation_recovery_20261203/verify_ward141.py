"""R141 native E14 algebra receipt: exact fixtures, not physical-lag estimates."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product, permutations
from math import prod
import sympy as sp
pins={
'ward140.md':'3bcc2a211f47a39b62a4946e71ddddb34c22a4e6',
'singlet138.md':'6d3cf21eeef72a772bed94a2976e079038d2b672',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
'flip117.md':'2f262908c32852321d5754cd941755124641bc73',
'fermion_stress116.md':'9e596893d82c9b2b042393efe0a6ad689a0c2fde',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'spectral_all_even_addendum.md':'b6cce2845664b5493c3b97946ff854266d9617ca',
'multitime_gauge_candidate.md':'22e2a91398944731008a761bcea767467f2c8df2',
'local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca',
'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
'lift_mgf_candidate.md':'e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4',
'actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be'}
here=Path(__file__).resolve().parent
for f,want in pins.items():
    roots=[here]
    if here.name=='r141_research':
        roots.extend(here.parent.glob('r*_research'))
        roots.extend(here.parent.glob('d06_r*'))
        roots.extend(here.parent.glob('r*_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203'))
    assert any((b:=p.read_bytes()) and sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==want for d in roots if (p:=d/f).is_file()), f

def mul(a,b):
    w,x,y,z=a; s,i,j,k=b
    return (w*s-x*i-y*j-z*k,w*i+x*s+y*k-z*j,w*j-x*k+y*s+z*i,w*k+x*j-y*i+z*s)
def conj(q):return (q[0],-q[1],-q[2],-q[3])
def unitq(v):
    n=sum(x*x for x in v)
    return tuple([F(1-n,1+n)]+[F(2*x,1+n) for x in v])
qs=[unitq(v) for v in [(1,2,3),(-1,2,0),(3,0,-2),(0,1,1),(0,0,0)]]
ns=0
for U,V,i,side in product(qs,qs,range(3),range(2)):
    t=tuple(F(j==i+1,2) for j in range(4))
    op=(lambda q:mul(t,q)) if side==0 else (lambda q:mul(q,t))
    w=mul(U,conj(V))[0]; d1=mul(op(U),conj(V))[0]
    d0=mul(U,conj(op(V)))[0]; mixed=mul(op(U),conj(op(V)))[0]
    d11=mul(op(op(U)),conj(V))[0]
    assert d1+d0==0 and mixed==w/4 and d11==-w/4
    ns+=1
nc=0
for beta,a,b,c in product([F(4),F(9,2)],map(F,[-2,-1,0,1,2]),map(F,[-3,0,2]),map(F,[-2,1,2])):
    G0avg=-(a*a+b*b)/2+3*beta*c/8;G1=-a*b
    assert -(G0avg+G1)/(4*beta)-3*c/32==(a+b)**2/(8*beta)-3*c/16
    nc+=1
# Wilson temporal hop on 5 sites, 2 toy spin projectors and AP seam; generic nonnormal spatial matrix.
E=sp.eye(5); T=sp.zeros(5)
for i in range(5): T[i,(i+1)%5]=(-1 if i==4 else 1)
Pm=sp.diag(1,0); Pp=sp.diag(0,1); H=sp.kronecker_product(T,Pm)+sp.kronecker_product(T.T,Pp)
Hwrong=0; nt=0
for z in [1,2,3]:
    ds=sp.kronecker_product(E,sp.Matrix([[4,z],[-1,5]]))+sp.kronecker_product(T+T.T,sp.diag(1,2))/5
    d=ds-H; G=d.inv()
    for i in range(5):
        p=sp.kronecker_product(E[:,i]*E[:,i].T,sp.eye(2))
        val=(G*(p-ds*p*ds)).trace()
        assert val==(G*(p-H*p*H)).trace()-(p*d).trace()
        Hwrong+=int(val!=(G*(p-H.T*p*H)).trace()-(p*d).trace())
        nt+=1
assert Hwrong==nt
ne=0
for sv in product([F(0),F(1,7),F(1,3),F(3,2)],repeat=4):
    s=sorted(sv,reverse=True)
    for u in [F(1,5),F(1,2)]:
        assert prod(max(x,u) for x in s)==max(u**k*prod(s[:len(s)-k]) for k in range(len(s)+1))
        ne+=1
nk=0
for q,n,l in product([F(1,2),F(4,5),F(1),F(5,4)],range(1,5),range(1,5)):
    assert q**n-2*q**(n+l)+q**(n+2*l)==q**n*(1-q**l)**2>=0
    nk+=1
print(f'{len(pins)} native pins; {ns} exact noncommuting LL/RR endpoint signs and Hessians; {nc} centered two-cut assemblies; {nt} nonnormal AP projected EOM contractions/{Hwrong} wrong-adjoint countercontrols; {ne} complete singular caps; {nk} strict/tie two-arc lag kernels. PASS')
# Dyadic all-gap kernel, using exact q rather than rounded exponentials.
dy=0
for N in [128,256]:
  for W in [F(1,N),F(2,N),F(1,16),F(1,8)]:
    for q in [1-F(1,16*N),1-F(1,2*N),1-F(1,N),1-F(5,N),1-F(1,8),1-F(1,4),1-F(1,2)]:
      m=min(1-q,W*W/(1-q))*(1-q**N)
      weights=[(l,min(F(1,l),W*W*l)) for l in [2,4,8,16,32,64] if 4*l<=N]
      val=sum(w*(1-q**l)**2*(q**l+q**(N-3*l)) for l,w in weights)
      assert m/64<=val<=16*m and sum(w for _,w in weights)<=4*W
      dy+=1
print(f'{dy} exact rational dyadic transfer-kernel checks incl. sub-1/N and reverse arcs. PASS')
