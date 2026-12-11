"""Finite exact checks only: actual source pins, algebra/price/sampling guards."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from random import Random
import sys
import sympy as s

base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
pins={
"low_horizontal144.md":"3390c390214f11404eaee6e39cdd95004bf2d95b",
"weighted_vertical_band144.md":"c7207a85f39d795c2b28670874f046c64ea46e1c",
"cartan_horizontal145.md":"7e16a535d0773e3d22df6c7a49f3956f0e7a979f",
"cartan_geometry_ref145.md":"e1ab199444432e688e12d0b2b64cd1102c2380e2",
"gauge_neutral_jets145.md":"6dd861d5d6ed5cc500a8f1f56d991f064df88a90",
"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
"shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
"gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
"hodge141.md":"eea11f616385cf6e5717621754a39960232c3547",
"hodge_retardation142.md":"daf888b3ba1020593972701fba2d806780c8cb51",
"trap_inverse_filter144.md":"76cda2b4b8ca17a345885f74b41152d0899f986c",
"projector_derivative144.md":"c099ccfe9e32d06eb41ca86194e72380ab67cfb1",
}
for n,h in pins.items():
    b=(base/n).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

rng=Random(146)
count=0
for n in range(3,8):
    for m in range(1,n):
        for _ in range(4):
            while True:
                B=s.Matrix(m,n,lambda i,j:rng.randrange(-3,4))
                if B.rank()==m: break
            dB=s.Matrix(m,n,lambda i,j:rng.randrange(-2,3))
            L=B*B.T; R=L.inv(); C=B.T*B; Q=B.T*R*B; P=s.eye(n)-Q
            dC=dB.T*B+B.T*dB
            assert P*dC*P==s.zeros(n)
            dQ=P*dB.T*R*B+B.T*R*dB*P
            assert dQ.T==dQ and Q*dQ*Q==s.zeros(n) and P*dQ*P==s.zeros(n)
            dP=-dQ
            # Literal derivative of polynomial E=p(C)-P; p(0)=1.
            p=[s.Integer(1),s.Rational(-2,3),s.Rational(1,7),s.Rational(-1,31)]
            pn=sum([c*C**j for j,c in enumerate(p)],s.zeros(n)); E=pn-P
            dpoly=sum([p[j]*sum([C**k*dC*C**(j-1-k) for k in range(j)],s.zeros(n)) for j in range(1,len(p))],s.zeros(n))
            dE=dpoly-dP
            # Good spectral zero cluster: even the large p'(0) term vanishes.
            assert P*dE*P==s.zeros(n)
            assert B*pn==sum([p[j]*L**j*B for j in range(len(p))],s.zeros(m,n))
            dL=dB*B.T+B*dB.T
            dsite=sum([p[j]*sum([L**k*dL*L**(j-1-k) for k in range(j)],s.zeros(m)) for j in range(1,len(p))],s.zeros(m))
            psite=sum([p[j]*L**j for j in range(len(p))],s.zeros(m))
            assert dB*pn+B*dpoly==dsite*B+psite*dB
            # Gram exact sharp isometry and exact penalty annihilator for P.
            assert Q+P==s.eye(n) and P*P==P and B*P==s.zeros(m,n)
            count+=1

guards=0
for beta in [8,16,32,64,128]:
    for A in [beta**4,4*beta**4,25*beta**4]:
        for cap in [0,1,beta**2,beta**3,A,beta*A]:
            # Sufficient constant choices for the abstract recurrence with
            # unit prefactors before normalization; not claimed as physical constants.
            m=32*(beta*beta+(cap+beta-1)//beta)
            J=m//32
            factor=F(cap,beta*m)+F(beta*beta+J*J,m*m)
            assert factor<F(1,2)
            assert m>=beta*beta and J>0
            price=F(beta*beta,A)+F(cap,beta*A)
            if cap<=A: assert price<=F(beta*beta,A)+F(1,beta)
            if cap<=beta**3: assert price<=F(2*beta*beta,A)
            guards+=1
# Exact finite completing-square positive static form checks.
comps=0
for a in [2,4,8,16,32]:
    for h in map(F,[1,2,9,15]):
        for t in map(F,[0,1,2,3]):
            if t*t>h*a: continue
            stat=h-t*t/F(a)
            assert 0<=stat<=h
            for v in map(F,[-3,-1,0,1,3]):
                assert h+2*t*v+a*v*v==stat+a*(v+t/F(a))**2
                assert h+2*t*v+a*v*v>=stat
                comps+=1
# Finite-field nearest-grid uniqueness guards, not analytic Bernstein.
p=97
df=0
for N in [8,16,32]:
    omega=pow(5,(p-1)//N,p)
    assert pow(omega,N,p)==1 and pow(omega,N//2,p)!=1
    for deg in range((N-1)//2+1):
        coeff={j:rng.randrange(p) for j in range(-deg,deg+1)}
        val=[sum(c*pow(omega,(k*j)%N,p) for j,c in coeff.items())%p for k in range(N)]
        inv={j:sum(val[k]*pow(omega,(-k*j)%N,p) for k in range(N))*pow(N,-1,p)%p for j in coeff}
        assert inv==coeff
        df+=1
print(f"R146 {len(pins)} actual pinned blobs; {count} exact rectangular projection/polynomial/annihilator derivative identities; {guards} growing band tiling/cross price guards; {comps} exact static square completions; {df} cyclic no-alias fixtures. Analytic Hodge estimates separate.")
