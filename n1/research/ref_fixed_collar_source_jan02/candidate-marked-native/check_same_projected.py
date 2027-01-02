import random
import numpy as np
rng=random.Random(733)
def cart(n,F,d):
    out=np.zeros((n*d,n*d),complex)
    for x in range(n):
        for z,K in F.items():
            y=(x+z)%n
            out[x*d:(x+1)*d,y*d:(y+1)*d]+=(-1)**((x+z)//n)*K
    return out
def conv(F,G,d):
    H={}
    for x,A in F.items():
        for y,B in G.items():
            if x+y not in H:H[x+y]=np.zeros((d,d),complex)
            H[x+y]+=A@B
    return H
def mat(d):
    return np.array([[complex(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(d)] for _ in range(d)])
count=0
for n in range(2,12):
    for _ in range(30):
        d=3
        P={z:mat(d) for z in range(-n-2,n+3)}
        K={z:mat(d) for z in range(-2,3)}
        assert np.array_equal(cart(n,{z:A.conj() for z,A in P.items()},d),cart(n,P,d).conj())
        assert np.array_equal(cart(n,{-z:A.T for z,A in P.items()},d),cart(n,P,d).T)
        for b in (False,True):
            Q={z:A.conj() if b else A for z,A in P.items()}
            Qr={-z:A.T for z,A in Q.items()}
            C=cart(n,Q,d)
            I=conv(conv(Qr,K,d),Q,d)
            assert np.array_equal(cart(n,I,d),C.T@cart(n,K,d)@C)
            count+=1
print(count,'exact Gaussian-integer signed projected convolution comparisons PASS')
