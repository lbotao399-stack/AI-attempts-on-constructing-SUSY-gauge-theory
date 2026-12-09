"""Native R102 rational-arithmetic checks: finite two arcs; positive bandpass.
No Wilson numerical data are generated here. Run with Python >= 3.8.
"""
from fractions import Fraction as F
from math import prod

def cheb(n, x):
    if n == 0:
        return F(1)
    a, b = F(1), x
    for _ in range(1, n):
        a, b = b, 2*x*b-a
    return b

def run():
    ac = bc = 0
    orders = [(2,F(-1)), (3,F(-1,2)), (4,F(0)), (6,F(1,2))]
    for d,x in orders:
        for N in (d, 2*d, 6*d):
            for r in map(F, ('1/13','2/5','9/10','99/100')):
                rho = [(r**t+r**(N-t)) for t in range(N)]
                ft = sum(v*cheb(t,x) for t,v in enumerate(rho))
                s=(1-r)**2/r
                assert ft/sum(rho)==s/(s+2-2*x)
                assert sum(cheb(t,x) for t in range(N))==0
                ac+=1
    for L in range(2,8):
        z=[F(j*j,1+j) for j in range(1,L+1)]
        for b in range(1,L):
            c=[(-w)**(b-1)/prod(v-w for v in z if v!=w) for w in z]
            assert sum(c)==0
            for s in map(F,('1/100','1/3','1','4','25','500')):
                actual=sum(q*s/(s+w) for q,w in zip(c,z))
                assert 0<actual==s**b/prod(s+w for w in z)
                # Arbitrary time-frequency-independent contact cancels exactly.
                assert sum(q*(37+s/(s+w)) for q,w in zip(c,z))==actual
                bc+=1
    print(f"PASS: {ac} finite-clock ratios and static rejections; {bc} positive rational filters with exact contact cancellation.")
if __name__=='__main__':
    run()
