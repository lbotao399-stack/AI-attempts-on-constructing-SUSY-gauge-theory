#!/usr/bin/env python3
"""Exact rational structural checks: no Wilson sampling or physical bound."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from pathlib import Path
from hashlib import sha1
import sys

PINS = {
    "ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1",
    "ward_radial143.md":"19968dcd04c41c5cb153ebab174f652e394b979c",
    "ward_radial_referee143.md":"75ba50f0e20a22a651872d483afbcfd98ff1ec3c",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "local_center_decoder_six_addendum.md":"53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff",
    "lift_mgf_candidate.md":"e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4",
    "good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
    "ward_locality_split142.md":"f50d2d14176a51ef8f130b0529c3809096e87ad4",
    "ward_remaining144.md":"a5d5c39168f18c2c26eedb7a034864fe1b6e5e49",
    "smooth_collar148.md":"3a498cfbba873bbcde86c00c5b0bccaee9f3e700",
    "shift_cone148.md":"2642a938a028c2ec50b0d3364eee38d5ca863607",
}
base = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/"pins"
scope = Path("n1/research/november_d06_rotation_recovery_20261203")
for name, expected in PINS.items():
    f=base/name if (base/name).is_file() else base/scope/name
    raw=f.read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==expected, name

rng=Random(149)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def scale(a,s): return tuple(x*s for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return add(a,scale(b,-1))
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
    x,i,j,k=a; y,l,m,n=b
    return (x*y-i*l-j*m-k*n,x*l+i*y+j*n-k*m,
        x*m-i*n+j*y+k*l,x*n+i*m-j*l+k*y)
def rat(): return Q(rng.randrange(-8,9),rng.randrange(2,13))
def unit():
    z=tuple(rat() for _ in range(3)); d=dot(z,z)
    u=((1-d)/(1+d),*(2*x/(1+d) for x in z))
    assert dot(u,u)==1
    return u
basis=[tuple(Q(int(i==j)) for i in range(4)) for j in range(4)]
def gradient_c(u,s,inverse,pre):
    # actual left-quaternion generators, length 1/2; arbitrary fixed conjugation
    def loop(v):
        # c(u*s^*) or c(u^-1*s); both equal dot(u,s)
        return mul(mul(pre,mul(conj(v),s) if inverse else mul(v,conj(s))),conj(pre))
    assert loop(u)[0]==dot(u,s)
    return tuple(loop(scale(mul(e,u),Q(1,2)))[0] for e in basis[1:])

shared=linear=star=0
for case in range(90):
    n,u=unit(),unit()
    axes=[mul(n,e) for e in basis[1:]]
    # Three rational opposite transverse pairs ensure the actual six-staple
    # resultant exactly r*n, with variable positive rational r.
    staples=[]
    for a in axes:
        h=Q(rng.randrange(1,6),rng.randrange(7,12))
        c=(1-h*h)/(1+h*h); s=2*h/(1+h*h)
        staples += [add(scale(n,c),scale(a,s)),add(scale(n,c),scale(a,-s))]
    assert all(dot(v,v)==1 for v in staples)
    al=[dot(s,n) for s in staples]
    per=[sub(s,scale(n,x)) for s,x in zip(staples,al)]
    r=sum(al); assert r>1 and sum(dot(v,n) for v in per)==0
    for j in range(4): assert sum(s[j] for s in staples)==r*n[j]
    t=dot(u,n); zz=[dot(u,a) for a in per]; beta=Q(3+case,1); kappa=beta*r
    I=sum(1-dot(u,s) for s in staples)
    assert 6-r<=I and r*(1-t)==I-(6-r) and 1-t<=I
    assert all(dot(a,a)<=2*(1-c) for a,c in zip(per,al))
    star+=1
    # Nonlinear polynomial score fixture. The real F_c enters the proof only
    # by true directional differentiation and its pinned derivative bound.
    f,v=unit(),unit()
    def score(X): return dot(f,X)+2*dot(u,v)*dot(v,X)
    def X(A): return sub(scale(A,t),scale(n,dot(u,A)))
    def D(A,phi,dphi): return kappa*dot(u,A)*phi-dphi-phi*score(X(A))
    zaxes=[dot(u,a) for a in axes]
    V0=sub(scale(u,t),n)
    vec=(Q(0),)*4
    for a,z in zip(axes,zaxes): vec=add(vec,scale(X(a),z))
    assert vec==V0
    S=score(V0); D0=sum(D(a,z,t) for a,z in zip(axes,zaxes))
    assert kappa*(1-t*t)==3*t+S+D0
    for p,q in combinations(range(6),2):
        a,b=per[p],per[q]; c,d=al[p],al[q]; z,w=zz[p],zz[q]
        ga=gradient_c(u,staples[p],case%2==0,unit())
        gb=gradient_c(u,staples[q],case%3==0,unit())
        ab=dot(a,b)
        assert 4*dot(ga,gb)==dot(staples[p],staples[q])-dot(u,staples[p])*dot(u,staples[q])
        M=c*d*S+c*w+d*z-c*t*score(X(b))-d*t*score(X(a))-w*score(X(a))
        DD=c*d*D0-c*D(b,t,-w)-d*D(a,t,-z)-D(a,w,t*ab)
        assert 4*kappa*dot(ga,gb)==kappa*ab+(3*c*d-ab)*t+M+DD
        shared+=1
    # Opposite-face, no-common-link clover read: q exterior, p linear.
    p=case%6; s=staples[p]; q=unit(); pre=unit()
    def T(uu):
        vv=mul(mul(pre,mul(uu,conj(s))),conj(pre))
        return dot(vv[1:],q[1:])
    b=tuple(T(e) for e in basis); ell=T(n)
    assert T(u)==dot(b,u)
    B=sub(b,scale(n,ell)); z=dot(u,B)
    assert ell*ell <= (1-dot(n,s)**2)*dot(q[1:],q[1:])
    assert beta*T(u)==beta*ell+beta*ell*(t-1)+score(X(B))/r+D(B,Q(1),Q(0))/r
    linear += 1

# Actual geometric roster in 4D: all 24 quadrants, each two incident signed axes;
# same-plane shared adjacent quadrants 4 per plane and disjoint opposites 2.
faces=[]
for i,j in combinations(range(4),2):
    for a,b in product((-1,1),repeat=2):
        faces.append(((i,j),frozenset(((i,a),(j,b)))))
same=[len(A&B) for (p,A),(q,B) in combinations(faces,2) if p==q]
assert same.count(1)==24 and same.count(0)==12
counts={"EE":0,"EM":0,"MM":0}
for (p,A),(q,B) in combinations(faces,2):
    if len(A&B)==1:
        key="EE" if 0 in p and 0 in q else "EM" if (0 in p)!=(0 in q) else "MM"
        counts[key]+=1
assert counts=={"EE":36,"EM":48,"MM":36}
for x in (Q(1),Q(1,2)):
    epsilon,gamma=Q(1,16),Q(1,128)
    assert epsilon+gamma-3+2*x<0 # conservative R148 rare budget
    assert gamma-1-x<0          # R145 using true soft count
print(f"{len(PINS)} immutable source pins; {star} six-staple star guards; {shared} actual rational SU(2) angular pair and full Ward algebra cases; {linear} opposite-face linear Ward identities; all 36 same-plane and 120 incident pair roster checks; both rare-budget calendars PASS.")
