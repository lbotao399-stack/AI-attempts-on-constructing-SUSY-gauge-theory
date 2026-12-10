"""Independent finite cyclic, complex spectral norm, and actual-site Gaussian kernel guards."""
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from hashlib import sha1
base=Path(__file__).resolve().parents[1]
for name,h in [('r111_research/native_stress_candidate111.md','4bdf72ddcc85b10cab6873270fa63bec573754a5'),
               ('r111_research/spectral_stress_candidate.md','9860c490d9bef8ee1f227e0c0df65e2b463c5a9b'),
               ('r116_research/ward_far116.md','9dcfa3f04d992cad12cac8b5b1fedf37f29e49bc'),
               ('r126_research/shear126.md','431557479446b457c7d37c4fa360c64019624763')]:
    p=Path(__file__).resolve().parent/Path(name).name
    if not p.exists():p=base/name
    d=p.read_bytes(); assert sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==h
# Independent 24th-root cyclic field, finite disjoint slab with arbitrary real-even (mod p) short contacts.
P=97;N=24;d=2;w=pow(5,4,P);assert pow(w,N,P)==1 and pow(w,N//2,P)==P-1 and pow(w,N//3,P)!=1
zz=lambda n:(2-pow(w,n,P)-pow(w,-n,P))%P
ns=(4,5,6,7,8,9,10,11);Z=[zz(n) for n in ns]
assert len(set(Z))==len(Z)
def iv(x):return pow(x%P,-1,P)
def intp(Y,x):return sum(y*prod((x-k)*iv(z-k)%P for k in Z if k!=z) for y,z in zip(Y,Z))%P
def DFT(q,n,c0,c1):
    return sum((c0 if j==0 else c1 if j in (1,N-1) else pow(q,j-d,P)+pow(q,N-d-j,P))*pow(w,j*n,P) for j in range(N))%P
rings=ties=0
for q,n,short in product(range(18),range(1,4),[(-6,7),(2,-1),(8,11)]):
    x=zz(n);raw=(DFT(q,n,*short)-intp([DFT(q,k,*short) for k in ns],x))%P
    if q in (0,1):assert raw==0;ties+=1;continue
    s=(1-q)**2*iv(q)%P
    if any((k+s)%P==0 for k in Z+[x]):continue
    phi=prod((z-x)*iv(s+z)%P for z in Z)*iv(s+x)%P
    coeff=pow(q,-d-1,P)*(1-pow(q,N,P))*(1-q*q)%P
    assert raw==coeff*phi%P;rings+=1
# Complex intrinsic amplitudes, real common positive DC, explicit flux replacement.
norm2=lambda a:a[0]*a[0]+a[1]*a[1]
add=lambda a,b:(a[0]+b[0],a[1]+b[1])
sc=lambda k,a:(k*a[0],k*a[1])
ii=lambda a:(-a[1],a[0])
qvals=[F(1,4),F(3,5),F(99,100),F(1023,1024)]
Z=list(map(F,['1.3','1.5','1.8','2.0','2.3','2.7','3.1','3.6']))
t=F('0.9'); normcases=signcases=0
for x,N in product([F(1,100),F(1,64),F(1,8),F(1,4)],[24,48,96]):
    Psin=x*(1-x/4)
    D=[];A=[];V=[];flux=[];pivot=0
    for i,q in enumerate(qvals):
        s=(1-q)**2/q;sig=(1/q-q)/2
        dc=sum(q**j for j in range(N))*(1+q)
        ph=lambda y:prod((z-y)/(z+s) for z in Z)/(s+y)
        k=Psin*ph(x)/(1+s/4)
        assert sig*sig==s*(1+s/4) and 0<k<=x/(s+x)
        assert x*ph(x)<=t*prod(z/(z-t) for z in Z)*ph(t)
        a=(F(3+i,7),F(i-2,5));u=ii((F(i-1,3),F(2*i+1,13)))
        aa=sc(sig,a);b=add(aa,u)
        ww=k*dc
        A.append(ww*norm2(aa));V.append(ww*norm2(b));flux.append(ww*norm2(u))
        pivot+=dc*s*ph(t)*norm2(a)
        D.append(dc*Psin*s*ph(x)*norm2(a))
    a,v,u=sum(A),sum(V),sum(flux)
    assert a==sum(D)
    # sqrt(v)-sqrt(a) absolute <=sqrt(u), squared without irrational roots.
    if a+v-u>=0:assert (a+v-u)**2<=4*a*v
    normcases+=1
    for B,c in product([F(-3,4),0,F(1,8),F(10,3)],[F(-4,5),0,F(29,9)]):
        assert abs(abs(B-(a+c))-a)<=abs(B)+abs(c)
        assert max(B-(a+c),0)<=abs(B)+abs(c)
        signcases+=1
# Actual Gaussian eigenfunction algebra: h represented by rational q, so cosh h, sinh h rational.
# Integrating e^{-(y-x)^2/2-omega^2(x²+y²)/4 - g y²/2} yields
# ground exponent a -1/(4a), with g=sinh h, a=1/2+omega²/4+g/2.
mehler=0
for q in [F(1,9),F(2,7),F(3,4),F(23,24),F(999,1000)]:
    ch=(q+1/q)/2;g=(1/q-q)/2;om2=2*(ch-1)
    a=F(1,2)+om2/4+g/2
    assert a==1/(2*q)
    assert F(1,2)+om2/4-1/(4*a)==g/2
    assert 1/(2*a)==q
    mehler+=1
print(f'PASS 4 source pins; {rings} independent 24-clock cyclotomic interpolations and {ties} endpoint ties; {normcases} exact positive complex spectral Ward norm tests, {signcases} sign cells, {mehler} genuine Gaussian transfer eigenfunction guards.')
