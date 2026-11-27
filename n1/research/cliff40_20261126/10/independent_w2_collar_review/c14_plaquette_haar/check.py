from fractions import Fraction as Q
from math import comb, factorial
def compositions(p):
    for a in range(p+1):
        for b in range(p-a+1):
            for c in range(p-a-b+1):
                yield a,b,c,p-a-b-c
def rising(a,k):
    r=Q(1)
    for t in range(k): r*=a+t
    return r
def sphere(e):
    if any(x%2 for x in e):return Q(0)
    k=[x//2 for x in e]
    v=Q(1)
    for j in k:v*=rising(Q(1,2),j)
    return v/rising(Q(2),sum(k))
for p in range(11):
    n=c=im=Q(0)
    for t in compositions(p):
        coeff=Q(2**p*factorial(p))
        for k in t: coeff/=factorial(k)
        for j in range(4):
            u=list(t);u[j]+=1
            v=coeff*sphere(u)**2
            n+=2*v
            if j in (0,3): c+=2*v
        for sign,j,k in ((1,0,3),(-1,3,0)):
            a=list(t);a[j]+=1
            b=list(t);b[k]+=1
            moment=sphere(a)*sphere(b)
            assert moment==0  # simultaneous evenness for both factors is impossible
            im+=2*coeff*sign*moment
    assert n==2**(p+1)*sphere((p+1,0,0,0)) and c==n/2 and im==0
    if p==1: assert (n,c)==(1,Q(1,2))
    if p==3: assert (n,c)==(2,1)
# Certify I2/I1 using strictly rational series and a uniform geometric tail.
def I(n,beta,L=35):
    u=beta/2
    t=[u**(2*k+n)/(factorial(k)*factorial(k+n)) for k in range(L+2)]
    r=u*u/((L+2)*(L+n+2));assert r<1
    return sum(t[:-1]),sum(t[:-1])+t[-1]/(1-r)
a,b=I(1,Q(8)),I(2,Q(8))
lo,hi=b[0]/a[1],b[1]/a[0]
assert Q('0.8192494103556204')<lo<=hi<Q('0.8192494103556207')
assert 2*lo>Q('1.6384988207112408') and 2*hi<Q('1.6384988207112414')
print('PASS exact Haar polynomials chi^0 through chi^10; charged=neutral/2')
print('PASS normalized beta=8 isolated neutral ~',float(2*lo),'charged ~',float(lo))
print('PASS electric J=1 both use e1^2; no full Fock or lattice weight included')
