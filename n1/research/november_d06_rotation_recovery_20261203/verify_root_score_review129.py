"""Independent exact fixtures for the R129 all-field Wilson form and polynomial Hessian.
Standard library only. Run in the published D06 directory or the dated staging layout."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import hashlib

HERE=Path(__file__).resolve().parent
def pin(name,sha):
    for p in (HERE/name,HERE.parent/"r128_leads"/"flat_replay"/name):
        if p.is_file():
            b=p.read_bytes(); assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==sha,(name,sha);return
    raise FileNotFoundError(name)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def trn(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(x,y) for y in zip(*B)] for x in A]
def plus(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def times(A,c):return [[c*x for x in row] for row in A]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def dg(v):return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def polyprod(A,B):
    # Matrix polynomial jets with raw Taylor coefficients (no factorials).
    return [sum_matrix([mm(A[j],B[k-j]) for j in range(k+1)]) for k in range(3)]
def sum_matrix(seq):
    Z=seq[0]
    for M in seq[1:]:Z=plus(Z,M)
    return Z

def f(x,d,B):
    return x/(B*B)*sum((1-x*x/(B*B))**k for k in range(d))
def fp(x,d,B):
    t=1-x*x/(B*B)
    return sum(t**k for k in range(d))/(B*B) - 2*x*x/(B**4)*sum(k*t**(k-1) for k in range(1,d))
def dd(x,y,d,B):
    return fp(x,d,B) if x==y else (f(x,d,B)-f(y,d,B))/(x-y)

def jets():
    B=F(4)
    # Householder mixes all position components (not an eigen-aligned profile).
    u=[1,2,-2];R=[[F(i==j)-F(2*u[i]*u[j],9) for j in range(3)] for i in range(3)]
    eye=dg([F(1)]*3);z=dg([F(0)]*3);assert mm(R,trn(R))==eye
    scalar=0;hessian=0
    for m in (1,2,3,5):
        d=m*m; eps=B/m
        grid=set([F(0),B,-B,B/2,-B/2,eps/8,-eps/8,eps/2,-eps/2,eps,-eps,B*F(7,8),-B*F(7,8)])
        for x,y in product(grid,repeat=2):
            assert abs(dd(x,y,d,B))*(abs(x)+eps)*(abs(y)+eps)<=12
            scalar+=1
        for ev in ([F(0),F(0),-B/2],[-B/2,-B/2,B/2],[-eps/4,F(0),3*eps/8],[-3*B/4,eps/8,7*B/8]):
            H=mm(mm(R,dg(ev)),trn(R))
            for J,K in ((dg([3,-2,1]),z),(dg([0,2,0]),z),([[1,2,-1],[2,-3,0],[-1,0,0]],[[0,1,0],[1,-2,3],[0,3,1]])):
                Ht=[H,J,times(K,F(1,2))];Q=polyprod(Ht,Ht);T=[plus(eye,times(Q[0],-1/B**2)),times(Q[1],-1/B**2),times(Q[2],-1/B**2)];pw=[eye,z,z]
                g1=g2=F(0)
                for n in range(1,d+1):
                    pw=polyprod(pw,T);g1-=trace(pw[1])/F(4*n);g2-=trace(pw[2])/F(2*n)
                j=mm(mm(trn(R),J),R);k=mm(mm(trn(R),K),R)
                got1=sum(f(x,d,B)*j[i][i] for i,x in enumerate(ev))/2
                lin=sum(f(x,d,B)*k[i][i] for i,x in enumerate(ev))/2
                second=sum(dd(x,y,d,B)*j[i][l]**2 for i,x in enumerate(ev) for l,y in enumerate(ev))/2
                assert (g1,g2)==(got1,lin+second)
                w=[1/(abs(x)+eps) for x in ev]
                s=sum(w[i]*w[l]*j[i][l]**2 for i in range(3) for l in range(3))
                assert abs(second)<=6*s and s<=trace(mm(dg([v*v for v in w]),mm(j,j)))
                if J==dg([J[t][t] for t in range(3)]):
                    wx=mm(mm(R,dg(w)),trn(R))
                    assert s <= sum(abs(J[i][i])*wx[i][i] for i in range(3))**2
                hessian+=1
    return scalar,hessian

# Exact noncommuting SO(3) adjoints of SU(2) quarter/half turns. Each column
# map records its destination signed coordinate. Paired signs never touch spin.
rot=[((0,1),(1,1),(2,1)),((0,1),(2,1),(1,-1)),((2,-1),(1,1),(0,1)),((1,1),(0,-1),(2,1)),((0,-1),(1,1),(2,-1))]
def inv(M):
    w=[None]*3
    for i,(j,s) in enumerate(M):w[j]=(i,s)
    return tuple(w)
def lift_spin(g,s,im):
    a,b=divmod(s,2);sg=1;p=0
    if g==0:a^=1
    elif g==1:p=1 if not a else 3;a^=1
    elif g==2:sg=(-1)**a;b^=1
    elif g==3:sg=(-1)**a;p=1 if not b else 3;b^=1
    elif g==4:sg=(-1)**(a+b)
    else:raise AssertionError
    if p==1:sg*=(-1)**im;im^=1
    elif p==3:sg*=-(-1)**im;im^=1
    return 2*a+b,im,sg

def wilson(N,mask):
    sites=list(product(range(N),repeat=4));si={x:i for i,x in enumerate(sites)}
    bonds=[]
    for x in sites:
        for mu in range(4):
            y=list(x);y[mu]=(y[mu]+1)%N;y=tuple(y);seam=-1 if x[mu]==N-1 and mask&(1<<mu) else 1
            q=(11*si[x]+7*mu+si[y]**2+sum((j+2)*a for j,a in enumerate(x)))%len(rot)
            M=tuple((j,s*seam) for j,s in rot[q]);bonds.append((si[x],si[y],mu,M))
    dim=len(sites)*24
    def ix(x,s,c,im):return ((4*x+s)*3+c)*2+im
    mass=[-(1+(i*7)%3) for i in range(len(sites))] # mass/site=mass integer /32
    def D(v):
        w=[(128+mass[i//24])*a for i,a in enumerate(v)] # 32(D) with onsite 4 + mass
        kin=0
        for x,y,g,M in bonds:
            for s,c,im in product(range(4),range(3),range(2)):
                j,sg=M[c];a=ix(x,s,j,im);b=ix(y,s,c,im)
                ss,ii,spin=lift_spin(g,s,im)
                w[a]-=16*sg*v[b];w[b]-=16*sg*v[a]
                w[ix(x,ss,j,ii)]+=16*spin*sg*v[b];w[ix(y,ss,c,ii)]-=16*spin*sg*v[a]
                kin+=16*(v[a]-sg*v[b])**2
        assert dot(v,w)==kin+sum(mass[i//24]*a*a for i,a in enumerate(v))
        return w
    def G5(v):return [(-1)**((i//12)%2+(i//6)%2)*a for i,a in enumerate(v)]
    a=[(i*i+5*i+7)%17-8 for i in range(dim)];b=[(i**3+11*i+2)%23-11 for i in range(dim)]
    Da,Db=D(a),D(b);Ha,Hb=G5(Da),G5(Db)
    assert dot(a,Hb)==dot(Ha,b) and dot(Ha,Hb)==dot(Da,Db)
    # Path-counting domination of the full signed 3x3 return kernel at each
    # order of the scalar resolvent Neumann series (valid also on AP seams).
    out=0
    for start in [0,len(sites)-1]:
        nonab=[[[int(i==j and x==start) for j in range(3)] for i in range(3)] for x in range(len(sites))]
        free=[int(x==start) for x in range(len(sites))]
        for step in range(1,11):
            nxt=[[[0]*3 for _ in range(3)] for _ in sites];fc=[0]*len(sites)
            for x,y,g,M in bonds:
                fc[x]+=free[y];fc[y]+=free[x]
                for i,(j,sg) in enumerate(M):
                    for k in range(3):
                        nxt[x][j][k]+=sg*nonab[y][i][k];nxt[y][i][k]+=sg*nonab[x][j][k]
            free,nonab=fc,nxt
            for x in range(len(sites)):
                assert all(sum(map(abs,col))<=free[x] for col in zip(*nonab[x]))
                assert all(sum(map(abs,row))<=free[x] for row in nonab[x])
            out+=len(sites)
    return out

if __name__=="__main__":
    pin("compressed_gibbs_heatbath.md","69cec95f49d52927e6a12e564e7cd27e2de68d43")
    pin("actual_scalar_source_entropy.md","ef917c7b875f30f4472b435d31505faea48424c1")
    s,h=jets()
    r=sum(wilson(n,mask) for n in [2,3] for mask in [0,1,15])
    print(f"PASS: 2 immutable source pins; {s} rational divided differences, {h} exact noncommutative local/profile trace jet and weighted-HS fixtures; 6 four-dimensional signed-adjoint Wilson form/Hermiticity fixtures, {r} exact matrix-valued lattice path domination checks.")
