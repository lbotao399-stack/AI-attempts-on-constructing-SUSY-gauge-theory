"""Exact finite gold checks for alternative R144 positive majority thermal stencil."""
from math import comb
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
roots=[Path(sys.argv[1])] if len(sys.argv)>1 else [HERE,HERE.parent/'r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203']
for filename,sha in [('ward141.md','39ee8a6a75d999ead31524edeff52e23edb398d1'),('ward_slow142.md','101030f9bf6adcc7dce9a929df64f8cbfd9ba11a'),('ward_radial143.md','19968dcd04c41c5cb153ebab174f652e394b979c')]:
    r=next((p/filename for p in roots if (p/filename).is_file()),None)
    assert r is not None
    b=r.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha

def coeff(k):
    m=2*k
    return [sum(comb(m,j)*comb(j,i-(m-j))*(-1)**(i-(m-j))
                for j in range(k,m+1) if 0<=i-(m-j)<=j) for i in range(m+1)]
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c
def ev(a,z):return sum(v*z**i for i,v in enumerate(a))
n=raw_count=0
for k in range(1,9):
    m=2*k; a=coeff(k); u=conv(a,a)
    assert sum(abs(i) for i in a)<=3**m and sum(abs(i) for i in u)<=3**(2*m)
    assert ev(a,F(1))==0
    for d in range(2,16):
        for num in range(1,d+1):
            t=F(num,d)
            f=ev(a,t); r=t**m*ev(a,1/t)
            assert f==sum(comb(m,j)*(1-t)**j*t**(m-j) for j in range(k,m+1))
            assert r==sum(comb(m,j)*(t-1)**j for j in range(k,m+1))
            assert 0<=f<=1 and f<=4*(1-t)
            assert t**m*abs(r)<=(t*(2-t))**m<=1
            assert t**m*abs(r)<=4*(1-t)
            if t<=F(1,4):assert f>=F(1,2)
            n+=1
    for l in (2,4):
        guard=(4*m+2)*l
        for N in (guard,guard+l):
            for q in (F(2,3),F(7,8),F(23,24),F(1)):
                t=q**l
                literal=sum(c*(q**((i+1)*l)+q**(N-(i+1)*l)) for i,c in enumerate(u))
                assert literal==q**l*ev(a,t)**2+q**(N-l)*ev(a,1/t)**2
                assert 0<=literal<=32*q**l*(1-t)**2
                raw_count+=1
for lgN in range(1,100):
    k=(lgN+3)//4;N=2**lgN
    assert 3**(4*k)<=81*N*N
    assert F(1,32)**(4*k) <=F(1,N**5)
print("3 actual source blobs;",n,"exact reciprocal, Markov, and interval guards;",raw_count,"original two-arc stencil polynomials; 99 binary-calendar budgets")
