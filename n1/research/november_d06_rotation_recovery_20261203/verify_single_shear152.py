"""Exact chart/source identities, NOT a Wilson continuum calculation. Pass immutable scope directory."""
import hashlib, itertools as I, sys
from pathlib import Path
scope=Path(sys.argv[1])
pins={'axial_marked_torque151.md':'a06fb27785fb63666c5590652f2e9242ba9b5357','pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed','marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'}
for name,oid in pins.items():
    b=(scope/name).read_bytes()
    assert hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==oid
N=8; L=97
inv=lambda x:pow(x%L,-1,L)
z=next(v for v in range(2,L) if pow(v,N,L)==1 and pow(v,N//2,L)!=1)
sn=lambda t:(pow(z,t%N,L)-pow(z,-t%N,L))*inv(2*pow(z,N//4,L))%L
D=list(I.product(range(-3,4),repeat=4)); E=[s for s in I.product((-1,1),repeat=4) if s[0]*s[1]*s[2]*s[3]==1]
def arr(h,i,t):
    l=list(h); l[i]=t; return tuple(l)
def C(h):
    cs=[(pow(z,k%N,L)+pow(z,-k%N,L))%L for k in h]
    return (sum(cs)**3 + 2*sum(v**4 for v in cs)+cs[0]*cs[1]*cs[2]*cs[3])%L
def der(h,i):
    return sum(a*(C(arr(h,i,h[i]+s))-C(arr(h,i,h[i]-s))) for s,a in enumerate((0,3*inv(4),-3*inv(20),inv(60))) if s)%L
def v(h):
    n=sum((u+3)*7**i for i,u in enumerate(h))
    return (pow(n+11,13,L)+pow(n+29,23,L))%L
nchecks=0; nonzero=0
for i,j in I.combinations(range(4),2):
    k,l=sorted({0,1,2,3}-{i,j})
    def W(h):
        a=list(h);a[i],a[j],a[k]=h[j],h[i],-h[k];return tuple(a)
    def T(h):
        a=list(h);a[k],a[l]=-h[l],h[k];return tuple(a)
    def v0(h):return sum(v(y) for y in [h,T(h),T(T(h)),T(T(T(h)))])*inv(4)%L
    u={h:(v0(W(h))-v0(h))*(h[j]*inv(sn(h[j])) if h[j] else 1)%L for h in D}
    w={h:sum(s[i]*s[j]*u[tuple(a*b for a,b in zip(s,h))] for s in E)*inv(8)%L for h in D}
    rigid=sum(v(h)*(h[i]*der(h,j)-h[j]*der(h,i)) for h in D)%L
    compensated=sum(w[h]*sn(h[j])*der(h,i) for h in D)%L
    assert rigid==compensated
    nonzero+=bool(rigid)
    for n in (0,1,-1):
        ex=lambda h:pow(z,(n*h[j])%N,L)
        assert sum(w[h]*ex(h) for h in D)%L==0
        for b in range(4):assert sum(w[h]*h[b]*ex(h) for h in D)%L==0
    assert sum(w[h]*h[k]*h[l] for h in D)%L==0
    for a,b in I.combinations_with_replacement(range(4),2):
        if (a,b)!=(i,j):assert sum(w[h]*h[a]*h[b] for h in D)%L==0
    nchecks+=len(D)
assert nonzero>=4
print(f'{len(pins)} immutable Git blobs; {nchecks} chart-plane profiles; six actual algebraic folds; {nonzero} nonzero controls; 90 soft value/gradient checks; 60 quadratic selection checks')
