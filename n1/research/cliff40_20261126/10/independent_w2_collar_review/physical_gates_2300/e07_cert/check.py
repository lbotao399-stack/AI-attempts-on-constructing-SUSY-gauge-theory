from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import sys,hashlib,runpy,json,io,numpy as np
from contextlib import redirect_stdout
sys.dont_write_bytecode=True
n2=Path(sys.argv[2]);native=Path(sys.argv[1])
assert hashlib.sha256(n2.read_bytes()).hexdigest()=='e9bb456f9ab684981ae044c011642a5036260651332a1c30c90b60a58330b526'
sav=sys.argv;sys.argv=[str(n2),str(native)]
with redirect_stdout(io.StringIO()):z=runpy.run_path(str(n2))
sys.argv=sav
def primes():
    x=1_000_001
    while x<1<<29:
        if all(x%i for i in range(3,isqrt(x)+1,2)):yield x
        x+=4
def imag(p):
    a=2
    while pow(a,(p-1)//2,p)!=p-1:a+=1
    r=pow(a,(p-1)//4,p)
    assert r*r%p==p-1
    return r
def reconstruct(R,I):
    n=len(R); assert R.shape==I.shape==(n,n) and not np.any(R+R.T) and not np.any(I+I.T)
    maxrow=int(np.max(np.sum(abs(R)+abs(I),axis=1)))
    bound=maxrow**(n//2)
    x=0;M=1;k=0;sent=[]
    for p in primes():
        i=imag(p);A=(R+i*I)%p
        q=z['pf_mod'](A,p)
        if k in (0,1):assert q*q%p==z['det_mod'](A,p)
        if M>2*bound:
            signed=x if x<=M//2 else x-M
            assert abs(signed)<=bound and signed%p==q
            return signed,M,bound,k,p,sent
        x+=M*((q-x)*pow(M,-1,p)%p);M*=p;k+=1
        if len(sent)<2:sent.append([p,q])
    raise ArithmeticError('CRT prime cap')
def ln_unit(y,K=46):
    assert 1<=y<=2
    z=(y-1)/(y+1);s=F(0);t=z
    for j in range(K):
        s+=2*t/(2*j+1);t*=z*z
    return s,s+2*t/((2*K+1)*(1-z*z))
def ln(x):
    e=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/(F(2)**e)
    if y<1:e-=1;y*=2
    if y>=2:e+=1;y/=2
    a,b=ln_unit(y);c,d=ln_unit(F(2))
    return a+min(e*c,e*d),b+max(e*c,e*d)
def dec(x,side,dp=32):
    y=x*10**dp
    k=y.numerator//y.denominator+side
    return f'{k//10**dp}.{k%10**dp:0{dp}d}'
out=[]
for ap in (True,False):
    # Native fixture: all nontrivial quaternions have denominator 5 and exact unit norm,
    # adjoints have /25 and each gamma projector contributes at most /2.
    D,A=z['make'](z['geo'](1),ap)
    R=np.rint(A.real*50).astype(np.int64)
    I=np.rint(A.imag*50).astype(np.int64)
    assert np.max(abs(A-(R+1j*I)/50))<2e-15
    x,M,b,k,p,pre=reconstruct(R,I)
    # Orientation is independent: fixture's nonparallel based spatial loops give W>0
    # and no zero from m=0 to large positive mass, where Pf sign is native +.
    assert x>0
    exact=F(x,50**(len(A)//2)); l,h=ln(exact)
    assert h-l<F(1,10**39)
    f=z['pf_float'](A)[1];l0,h0=float(l),float(h)
    assert abs(f-(l0+h0)/2)<1e-11
    lo,hi=dec(l,0),dec(h,1)
    assert F(lo)<=l<=h<=F(hi)
    out.append(dict(AP=ap,certified_positive_independent_W=True,
        raw_exact_integer_Pf_numerator_sha256=hashlib.sha256(str(x).encode()).hexdigest(),
        CRT_prime_count=k,CRT_bound_bit_length=b.bit_length(),unused_prime=p,
        first_residues=pre,log_abs_native_Pf=[lo,hi],engineering_float_difference=abs(f-(l0+h0)/2)))
print(json.dumps(dict(status='PASS',small_native_N2_m0_odd_AP_P=out,
    native_N6_factor_run=False,negative_mass_sign_proved=False,thermal_trace_error_certified=False),indent=2))
