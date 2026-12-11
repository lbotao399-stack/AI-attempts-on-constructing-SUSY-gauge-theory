"""Exact finite algebra, inverse derivative and actual source pins; no continuum formalization."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from random import Random
from itertools import product
import sys
import sympy as s
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
pins={
"gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
"hodge_static142.md":"8c3c379bef44cd5e3f5e801d45583a260f5b7e80",
"hessian_curl146.md":"412644792fbfac8be6261f400ff0116c4184d62a",
"hessian_referee146.md":"a1911cc586c53d645999b7efc6ff184ae6f0ed46",
"trap_inverse_filter144.md":"76cda2b4b8ca17a345885f74b41152d0899f986c",
"gauge_neutral_jets145.md":"6dd861d5d6ed5cc500a8f1f56d991f064df88a90",
"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
"vertical_traps144.md":"014188c5e228daeebf1a093f66a024f5c2c180b7"}
for n,h in pins.items():
    b=(base/n).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n
r=Random(147)
def mat(m,n):return s.Matrix(m,n,lambda i,j:r.randrange(-3,4))
checks=0
# All rectangular operators, distinct complex reflected rows, true high cutoff at full rank here.
for n in (3,4,5,6):
    for m in range(1,n):
        for _ in range(4):
            while True:
                B=mat(m,n)
                if B.rank()==m:break
            L=B*B.T;D=L.inv();P=s.eye(n)-B.T*D*B;v1=mat(m,n);v2=mat(m,n)
            w0=P*mat(n,1);w1=P*mat(n,1)-B.T*D*v1*w0
            w2=P*mat(n,1)-B.T*D*(v1*w1+v2*w0)
            assert B*w0==s.zeros(m,1) and B*w1==-v1*w0 and B*w2==-v1*w1-v2*w0
            a=s.Integer(7);J1=a*(B.T*v1+v1.T*B);J2=a*(v1.T*v1+B.T*v2+v2.T*B)
            h=J2*w0+J1*w1
            assert h==a*B.T*(v2*w0+v1*w1) and P*h==s.zeros(n,1)
            j=J1*w1; ss=v1*w1
            # exact leftover terms after pure penalty cancellation (not presumed zero)
            ll=mat(n,1)
            assert (ll.T*(J1*B.T*D*v1-J2)*w1)==a*ll.T*(B.T*(v1*B.T*D*v1-v2)-v2.T*B)*w1
            checks+=1
# Finite derivative check with arbitrary polynomial field coefficient and drift,
# evaluated exactly at x=0 avoids costly symbolic matrix inverses depending on x.
inv=0
for n in (2,3,4):
    for _ in range(7):
        C=mat(n,n);L=C.T*C+2*s.eye(n);D=L.inv()
        C1=mat(n,n);L1=C1+C1.T
        C2=mat(n,n);L2=C2+C2.T
        drift=s.Integer(r.randrange(-3,4))
        D1=-D*L1*D;D2=2*D*L1*D*L1*D-D*L2*D
        assert D2*L+2*D1*L1+D*L2==s.zeros(n)
        H0L=-L2-drift*L1
        assert -D2-drift*D1==-D*H0L*D-2*D*L1*D*L1*D
        inv+=1
# Exact Fourier integration on circle: H0=-d², q>0, kinetic and potential.
# Laurent polynomial in z=e^{i theta} and normalized mean coefficient.
z=s.symbols('z');c=(z+1/z)/2;u=1+c/4;q=1-c/2
der=lambda f:s.expand(s.I*z*s.diff(f,z))
H=lambda f:-der(der(f))
mean=lambda f:s.expand(f).coeff(z,0)
assert mean(H(u)*q*u)==-s.Rational(1,32)
assert mean(der(u)*q*der(u))==s.Rational(1,32)
assert mean(u*H(q)*u)/2==-s.Rational(1,16)
print(f"{len(pins)} authentic pins; {checks} rectangular Ward, pure penalty and ordered remainder checks; {inv} exact inverse/drift derivatives; circle sign -1/32 with positive kinetic +1/32, local potential -1/16. Finite guards only.")
