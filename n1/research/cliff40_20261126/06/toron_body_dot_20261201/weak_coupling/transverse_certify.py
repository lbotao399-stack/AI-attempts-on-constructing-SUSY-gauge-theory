"""Conservative IEEE-754 norm-error enclosure for exact AP transverse jets."""
import numpy as np
from math import sqrt
from itertools import product
from transverse_contact import I,g

# 2^-40 is >8000 times binary64 unit roundoff. Using an l1 complex absolute
# value (abs Re + abs Im), no nontrivial library functions used for radii.
U=2.0**-40
MIN=2.0**-900
def norm(A):return pad(np.max(np.sum(abs(A.real)+abs(A.imag),axis=1)))
def pad(x):return float(x)*(1+U)+MIN
class C:
    def __init__(self,a,e=0):
        self.a=a; self.e=e
    def __neg__(self):return C(-self.a,self.e)
    def __add__(self,o):return C(self.a+o.a,pad(self.e+o.e+U*(norm(self.a)+norm(o.a))))
    def __sub__(self,o):return self+-o
    def __matmul__(self,o):
        n,m=norm(self.a),norm(o.a)
        d=self.a.shape[1]
        e=pad(n*o.e+m*self.e+self.e*o.e+U*d*n*m)
        return C(self.a@o.a,e)
    def inv(self):
        n=self.a.shape[0]; trial=C(np.linalg.inv(self.a))
        r=C(np.eye(n))-self@trial
        eta=pad(norm(r.a)+r.e)
        assert eta<.01
        return C(trial.a,pad(norm(trial.a)*eta/(1-eta)))
    def trace(self):
        n=self.a.shape[0]
        return np.trace(self.a),pad(n*(self.e+U*norm(self.a)))

s=sqrt(3)/2
CS=[1,s,.5,0,-.5,-s,-1,-s,-.5,0,.5,s]
SN=[0,.5,s,1,s,.5,0,-.5,-s,-1,-s,-.5]

def certify(profile,m=1/2592):
    cur=0j; rad=0
    def add(z):
        nonlocal cur,rad
        a,e=z
        rad=pad(rad+e+U*(abs(cur.real)+abs(cur.imag)+abs(a.real)+abs(a.imag)))
        cur+=a
    for co in product(range(2),repeat=3):
        S=[C(np.eye(8)),C(np.zeros((8,8))),C(np.zeros((8,8)))]
        for alias in product(range(3),repeat=3):
            k0,k2,k3=[2*(q+2*j)+(u==0) for u,(q,j) in enumerate(zip(co,alias))]
            D=np.zeros((3,24,24),complex)
            for x in range(6):
                row=slice(4*x,4*x+4)
                D[0,row,row]=(4+m)*I-sum(CS[k]*I-1j*SN[k]*g[u] for u,k in ((0,k0),(2,k2),(3,k3)))
                D[0,row,slice(4*((x+1)%6),4*((x+1)%6)+4)]=-(I-g[1])/2
                D[0,row,slice(4*((x-1)%6),4*((x-1)%6)+4)]=-(I+g[1])/2
                D[1,row,row]=2*profile[x]*(SN[k0]*I+1j*CS[k0]*g[0])
                D[2,row,row]=2*profile[x]**2*(CS[k0]*I-1j*SN[k0]*g[0])
            # Each input entry uses <=20 operations and operands <=32.
            # 2^-36 bounds absolute complex entry errors by wide margins.
            D=[C(x,24*2**-36) for x in D]
            F0=D[0].inv(); F1=-(F0@D[1]@F0); F2=-(F0@(D[2]@F0+D[1]@F1))
            F=[F0,F1,F2]
            a=(F[0]@D[2]).trace()
            add(a);add(a);add((F[1]@D[1]).trace())
            Q=np.zeros((3,8,24),complex)
            # CS[k2], CS[k3] in {-1,-1/2,1/2,1}; exact sqrt(27)=3 sqrt(3).
            coeff=(1+2*CS[k2])*(1+2*CS[k3])/(27*sqrt(3))
            for c in range(2):
                center=(3*c)%6
                for dx in (-1,0,1):
                    x=(center+dx)%6
                    a,b=profile[center],profile[x]
                    Q[:,4*c:4*c+4,4*x:4*x+4]=np.array([1+2*CS[k0],-2*SN[k0]*(a+b),-2*CS[k0]*(a*a+b*b)])[:,None,None]*coeff*I
            # Use separate rectangular norm bounds after adjointing; an
            # infinity-norm bound may *not* be reused across transpose.
            QB=[C(x,24*2**-36) for x in Q]
            QT=[C(x.conj().T,8*2**-36) for x in Q]
            for k in range(3):
                for a in range(k+1):
                    for b in range(k-a+1):S[k]=S[k]+QB[a]@F[b]@QT[k-a-b]
        G=S[0].inv()
        a=(G@S[2]).trace()
        add(a);add(a);add((-(G@S[1]@G@S[1])).trace())
    assert abs(cur.imag)<rad
    return cur.real,rad

if __name__=='__main__':
    f=np.array([2,1,-1,-2,-1,1]); v=(-1)**np.arange(6)
    for r,lo,hi in ((f,-297,-296),(v,-385,-384),(f+v,-785,-784),(np.ones(6),-86,-85)):
        c,e=certify(r)
        assert lo<c-e and c+e<hi
        print(list(r),c,e,'in',lo,hi,flush=True)
