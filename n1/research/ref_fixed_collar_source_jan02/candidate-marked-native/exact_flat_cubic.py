"""Exact Gaussian-integer N=2 flat literal Paper.Step24 cubic coefficient.
No Fourier transform, diagonalization, floating point or QFT assumptions.
"""
import itertools
import numpy as np
I=1j
# Only used to initialize exact Gaussian unit entries (converted immediately).
gam=[[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
     [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
     [[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
     [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]
def pair(x):
    a=np.array(x);return (a.real.astype(np.int64),a.imag.astype(np.int64))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]@y[0]-x[1]@y[1],x[0]@y[1]+x[1]@y[0])
def sc(k,x):return (k*x[0],k*x[1])
def kron(x,y):return (np.kron(x[0],y[0])-np.kron(x[1],y[1]),np.kron(x[0],y[1])+np.kron(x[1],y[0]))
def ident(d):return pair(np.eye(d,dtype=np.int64))
def zz(x):return not(np.any(x[0]) or np.any(x[1]))
g=[pair(x) for x in gam]
Gamma=pair(np.diag([1,1,-1,-1]));C=pair([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]])
sites=list(itertools.product(range(2),repeat=4))
idx={x:i for i,x in enumerate(sites)}
def advance(x,mu):return tuple((u+(j==mu))%2 for j,u in enumerate(x))
T=[]
for mu in range(4):
    q=np.zeros((16,16),dtype=np.int64)
    for x in sites:q[idx[x],idx[advance(x,mu)]]=(-1 if x[mu]==1 else 1)
    assert np.array_equal(q.T,-q)
    T.append(q)
W=sc(3,ident(64))
for mu in range(4):W=add(W,kron(pair(T[mu]),g[mu]))
H=mul(kron(ident(16),Gamma),W)
assert zz(add(mul(H,H),sc(-13,ident(64))))
assert np.array_equal(H[0],H[0].T) and np.array_equal(H[1],-H[1].T)
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return -1 if sum(x>y for i,x in enumerate([a,b,c]) for y in [a,b,c][i+1:])%2 else 1
DG=[np.array([[-2*eps(a,b,c) for b in range(3)] for c in range(3)],dtype=np.int64) for a in range(3)]
CG=kron(ident(16),mul(C,Gamma))
x0=(0,0,0,0)
out=[{} for _ in range(4)]
checks=0
for mu in range(4):
    E=np.zeros((16,16),dtype=np.int64);E[idx[x0],idx[advance(x0,mu)]]=1
    K2=mul(kron(ident(16),Gamma),add(sc(-1,kron(pair(E-E.T),ident(4))),kron(pair(E+E.T),g[mu])))
    P=mul(CG,add(sc(13,K2),sc(-1,mul(mul(H,K2),H)))) # denominator 104 sqrt13
    for a in range(3):
        M=kron(P,pair(DG[a]))
        # form(M) is half the ordered sum; keep common denominator 208 sqrt13.
        for p,q in zip(*np.where((M[0]!=0)|(M[1]!=0))):
            if p==q:continue
            mr,mi=int(M[0][p,q]),int(M[1][p,q])
            for alpha in range(4):
                for sp in range(4):
                    lr,li=int(g[mu][0][alpha,sp]),int(g[mu][1][alpha,sp])
                    if not(lr or li):continue
                    r=(idx[x0]*4+sp)*3+a
                    if len({int(p),int(q),r})<3:continue
                    w=[int(p),int(q),r];sign=-1 if sum(u>v for i,u in enumerate(w) for v in w[i+1:])%2 else 1
                    # breaking = minus form(pairSlope) * turnField.
                    key=tuple(sorted(w));cr,ci=out[alpha].get(key,(0,0))
                    out[alpha][key]=(cr-sign*(mr*lr-mi*li),ci-sign*(mr*li+mi*lr))
                    checks+=1
def slot(i):return (sites[i//12],(i//3)%4,i%3)
for alpha in range(4):
    coeff={k:v for k,v in out[alpha].items() if v!=(0,0)}
    print('alpha',alpha,'nonzero monomials',len(coeff))
    if coeff:
        k=sorted(coeff)[0]
        print('witness',tuple(slot(i) for i in k),'numerator',coeff[k],'denominator 208 sqrt13')
        # choose simpler largest numerator too
        k=max(coeff,key=lambda x:abs(coeff[x][0])+abs(coeff[x][1]))
        print('max witness',tuple(slot(i) for i in k),'numerator',coeff[k])
assert all(any(v!=(0,0) for v in out[a].values()) for a in range(4))
print('PASS',checks,'exact nontrivial ordered cubic summands, no cancellation to zero.')
