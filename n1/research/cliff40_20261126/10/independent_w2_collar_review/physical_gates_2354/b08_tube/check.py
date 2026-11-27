from itertools import product
from fractions import Fraction as Q
n=6; arcs=(0,1,2,4,6)
# Inhomogeneous exact rational 2x2 transfer with fields h_t^spin and bonds j_t^(s s').
hs=[Q(2),Q(1,3),Q(5,3),Q(1,2),Q(1),Q(7,5)]
js=[Q(2),Q(3),Q(4),Q(5),Q(3),Q(2)]
states=(1,-1)
T=[[[h**s*j**(s*t) for t in states] for s in states] for h,j in zip(hs,js)]
MM=lambda a,b:[[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def weight(arr,tseq,start=0):
    w=Q(1)
    for j in range(len(tseq)-1): w*=arr[start+j][tseq[j]][tseq[j+1]]
    return w
mats=[]
for a,b in zip(arcs,arcs[1:]):
    m=[[Q(1),Q(0)],[Q(0),Q(1)]]
    for t in T[a:b]: m=MM(m,t)
    mats.append(m)
z=Q(0)
for rel in product(range(2),repeat=3):
    enumer=Q(0)
    for sig in product(range(2),repeat=n):
        if tuple(sig[0]^sig[j] for j in arcs[1:-1])!=rel: continue
        enumer+=weight(T,sig+(sig[0],))
    raw=sum(weight(mats,(k,)+tuple(k^v for v in rel)+(k,)) for k in range(2))
    assert raw==enumer
    z+=raw
assert z==sum(weight(T,s+(s[0],)) for s in product(range(2),repeat=n))
V=36**3; eps=Q(1,64); beta=4
assert beta*V*(4-160*eps)==279936
assert 279936 - 121000*Q(2303,1000)> 20 and 253*2**32<10**13
# Stronger explicit margin (e^31 > 10^13 follows from ln10<2.303).
assert 279936 - 121000*Q(2303,1000)> 13*Q(2303,1000)
print("PASS inhomogeneous 8-bin transfer = exact enumeration; 36^3 exponent arithmetic")
