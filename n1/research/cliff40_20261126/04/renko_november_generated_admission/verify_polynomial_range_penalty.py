"""Exact finite checks for the polynomial range/penalty bound.
This does not integrate the actual physical law or prove a changing-R limit."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod

def solve(M,b):
    n=len(b)
    a=[[F(x) for x in row]+[F(v)] for row,v in zip(M,b)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[k],a[j]=a[j],a[k]
        v=a[j][j]
        a[j]=[x/v for x in a[j]]
        for i in range(j+1,n):
            v=a[i][j]
            if v:
                a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    out=[F(0)]*n
    for i in range(n-1,-1,-1):
        out[i]=a[i][-1]-sum(a[i][j]*out[j] for j in range(i+1,n))
    return out

def key(x):
    return (x[0],tuple(sorted(abs(y) for y in x[1:])))

def left_neighbors(x,R):
    for axis in range(4):
        for s in (-1,1):
            y=list(x); y[axis]+=s
            top=0 if axis==0 else R
            if -R<=y[axis]<=top: yield tuple(y)

def potential(R):
    keys=[(j,z) for j in range(-R,1)
          for z in combinations_with_replacement(range(R+1),3)]
    idx={k:i for i,k in enumerate(keys)}
    M=[[F(0) for _ in keys] for _ in keys]
    rhs=[]
    for i,(j,z) in enumerate(keys):
        x=(j,*z)
        for y in left_neighbors(x,R):
            M[i][i]+=1
            M[i][idx[key(y)]]-=1
        if j==0: M[i][i]+=2
        rhs.append(int(x==(0,0,0,0)))
    vals=solve(M,rhs)
    def phi(x):
        if x[0]<=0: return vals[idx[key(x)]]
        return -vals[idx[key((1-x[0],*x[1:]))]]
    return phi,len(keys)

def outside(A,R):
    B=(1-A[0],*A[1:])
    x=list(A); path=[A]
    for axis,target in ((0,-R-1),(1,R+1),(0,R+2),(1,A[1]),(0,B[0])):
        while x[axis]!=target:
            x[axis]+=1 if x[axis]<target else -1
            path.append(tuple(x))
    assert path[-1]==B
    return path

def in_H(x,R):
    return -R<=x[0]<=R+1 and all(-R<=v<=R for v in x[1:])

slices=kirchhoff=0
for R in range(1,4):
    phi,n=potential(R)
    zs=list(product(range(-R,R+1),repeat=3))
    for j in range(-R,1):
        assert sum(phi((j,*z)) for z in zs)==F(1,2)
        slices+=1
    for x in product(range(-R,R+2),*([range(-R,R+1)]*3)):
        value=F(0)
        for axis in range(4):
            for s in (-1,1):
                y=list(x);y[axis]+=s;y=tuple(y)
                if in_H(y,R):value+=phi(x)-phi(y)
        assert value==int(x==(0,0,0,0))-int(x==(1,0,0,0))
        kirchhoff+=1
    A=max(((-R,*z) for z in zs),key=phi)
    B=(1-A[0],*A[1:])
    v=phi(A)-phi(B)
    assert v>=F(1,(2*R+1)**3)
    ell=len(outside(A,R))-1
    assert v*v/F(ell+2*R+1)>=F(1,(2*R+1)**6*(8*R+8))
    assert F(1,(2*R+1)**6*(8*R+8))>=F(1,512*(R+1)**7)
    print(f"R={R}, symmetry orbit dimension={n}, selected voltage={v}, path length={ell}")
print(f"PASS exact slice sums={slices}, full Kirchhoff equations={kirchhoff}")

paths=0
for R in range(1,8):
    r=R+1
    NH=(2*R+2)*(2*R+1)**3
    EH=(2*R+1)**4 + 3*(2*R)*(2*R+2)*(2*R+1)**2
    assert NH<=16*r**4 and EH<=64*r**4
    for z in product(range(-R,R+1),repeat=3):
        A=(-R,*z)
        path=outside(A,R); ell=len(path)-1
        assert ell==2+2*(R+1-z[0])+(2*R+3)
        assert ell<=7*r and len(path)==len(set(path))
        assert all(not in_H(x,R) for x in path[1:-1])
        assert all(sum(abs(a-b) for a,b in zip(x,y))==1 for x,y in zip(path,path[1:]))
        assert EH+ell<=71*r**4 and 8*r+ell<=15*r
        paths+=1
print(f"PASS complete exterior-path geometry/count={paths}")

counts=0
for R,L,Cw,Rstar,K0 in product(range(1,15),(3,9),(F(2,3),F(4)),(5,12),(F(1),F(2,5))):
    r=R+1
    A=15*Cw+225*L*L
    D=2*Rstar+30*L+3
    K=852*A*A*D**4*L**4*K0
    for m in (1,3*r,8*r+1,15*r):
        BC=(m*Cw+m*m*L*L)**2*6*(2*Rstar+2*m*L+3)**4*L**4*K0
        assert 2*71*r**4*BC<=K*r**12
        counts+=1
    delta=F(1,512*r**7)
    p=1/(1024*K*r**19)
    assert delta-p*K*r**12==F(1,1024*r**7)
    counts+=1
print(f"PASS exact latent-budget and threshold={counts}")
