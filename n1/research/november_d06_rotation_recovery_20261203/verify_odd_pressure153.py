"""Exact finite checks for the R153 alternating odd-pressure supplier (not its Wilson rate)."""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from hashlib import sha1
from random import Random
import sys
def check_pins(root):
    required={"pressure_rank152.md":"e3379c542eac7df2a4ca0b26ff87fb98b0435b38","replica_routing152.md":"8fd60d0008fe61625f560c90957e5d18fd47f431","smeared_transmission152.md":"6477cbb79e9d750b019c049837e52a179d270468","pressure_moment_dictionary151.md":"a67f28be5e27527231a960e25045ab0da32dbaed","near_angular_window.md":"42dd68ec970da91dcce4d638c9515416465b43cd"}
    for name,want in required.items():
        data=(root/name).read_bytes()
        assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==want
def perm_sign(p):return (-1)**sum(p[j]<p[i] for i in range(3) for j in range(i+1,3))
perms=list(permutations(range(3)))
def detperm(B):
    vals=[B[0][p[0]]*B[1][p[1]]*B[2][p[2]] for p in perms]
    return sum(perm_sign(p)*v for p,v in zip(perms,vals)),sum(vals)
def cov(law):
    assert sum(w for w,v in law)==1
    mean=tuple(sum(w*v[i] for w,v in law) for i in (0,1))
    return [[sum(w*(v[i]-mean[i])*(v[j]-mean[j]) for w,v in law) for j in (0,1)] for i in (0,1)]
def det2(b):return b[0][0]*b[1][1]-b[0][1]*b[1][0]
def toy():
    # Fine held Y'=(Y,S); S adds an asymmetric strictly positive read. Only Y is quarter-turn invariant.
    group=range(4)
    pts=[(1,0),(0,1),(-1,0),(0,-1)]
    k=[6,1,2,1]
    ys=list(product(group,range(2)))
    def base(x,y):return F(k[(x-y)%4],40)
    def p(x,y):
        y0,s=y
        t=F(4 if x==0 else 1,5)
        return base(x,y0)*(t if s else 1-t)
    def posterior(outer,joint):
        vals={}
        for y in outer:
            w=sum(joint(x,y) for x in group)
            vals[y]=(w,tuple(sum(joint(x,y)*pts[x][i] for x in group)/w for i in (0,1)))
        return vals
    coarse=posterior(group,base); fine=posterior(ys,p)
    C=cov(coarse.values());D=cov(fine.values())
    assert C[0][0]==C[1][1]>0 and C[0][1]==0 and D[0][0]!=D[1][1]
    E=[[D[i][j]-C[i][j] for j in range(2)] for i in range(2)]
    assert E[0][0]>=0 and E[1][1]>=0 and det2(E)>=0 and C[0][0]**2<=det2(D)
    # Real normalized conditional-core law; no symmetrization of unequal tilted replicas.
    cases=[(ys[0],ys[2],ys[5]),(ys[1],ys[4],ys[7]),(ys[0],ys[1],ys[3]),(ys[0],ys[0],ys[2])]
    for labels in cases:
        z=[fine[y][0] for y in labels]
        ay=detperm([[1]*3,[fine[y][1][0] for y in labels],[fine[y][1][1] for y in labels]])[0]; rhs=0
        for xs in product(group,repeat=3):
            B=[[p(x,y) for y in labels] for x in xs]
            da,pe=detperm(B)
            ax=detperm([[1]*3,[pts[x][0] for x in xs],[pts[x][1] for x in xs]])[0]
            rhs+=ax*da/pe*B[0][0]*B[1][1]*B[2][2]/(z[0]*z[1]*z[2])
        assert ay==rhs
    # Four-layer chain with one common complement (y,z) conditioning both ends.
    lhs=rhs=0
    for a,b,y,z in product(group,repeat=4):
        W=base(y,z)*4*base(a,y)*4*base(b,z)
        lhs+=W*pts[a][0]*pts[b][0]
        rhs+=W*coarse[y][1][0]*coarse[z][1][0]
    assert 0<lhs==rhs<=C[0][0]
    # Alternative character can vanish with nearly preserved standard-channel contrast.
    B=[[100,100,1],[100,100,1],[1,1,100]]
    d,pe=detperm(B)
    val=[1,1,-2]
    corr=sum(sum(val[i]*val[t[i]] for i in range(3))*B[0][t[0]]*B[1][t[1]]*B[2][t[2]] for t in perms)
    assert d==0 and F(corr,6*pe)>F(99,100)
def sliding():
    n=32;D=(-1,0,1); vs=((1,1,1),(-1,2,-1),(-1,0,1))
    sig=(1,1,-1)
    s=[(i*i+5*i+1)%11 for i in range(n)]
    C=[sum(s[i]*s[(i+h)%n] for i in range(n)) for h in range(n)]
    d=[int(min(i,n-i) in (7,8)) for i in range(n)]
    K=[d[(i+2)%n]+d[(i-2)%n]-2*d[i] for i in range(n)]
    assert all(sum(K[e::2])==0 for e in (0,1))
    rhs=0
    for i,v in enumerate(vs):
        for j,w in enumerate(vs):
            cm=[]; cc=[]
            norms=sum(x*x for x in v)*sum(x*x for x in w)
            for h in range(n):
                cm.append(F(sum(v[k]*w[l]*K[(h+D[l]-D[k])%n] for k in range(3) for l in range(3)),norms))
                cc.append(sum(v[k]*w[l]*C[(h+D[l]-D[k])%n] for k in range(3) for l in range(3)))
            assert all(sum(cm[e::2])==0 for e in (0,1))
            assert all(cc[-h%n]==sig[i]*sig[j]*cc[h] for h in range(n))
            if sig[i]*sig[j]==1:
                for t in (2,4,6):
                    assert all(cc[(-h)%n]-cc[(-h-t)%n]==-(cc[(h+t)%n]-cc[h]) for h in range(n))
            rhs+=sum(x*y for x,y in zip(cm,cc))
    assert sum(k*c for k,c in zip(K,C))==rhs/9!=0
def paths():
    rng=Random(153)
    def shortest(x,n):return tuple((v+n//2)%n-n//2 for v in x)
    def mag(x):return max(map(abs,x))
    check=0
    for n,r in [(512,128),(1024,256),(2048,512),(8192,512)]:
        level=r//4; step=(r//32)//2*2
        for trial in range(100):
            while True:
                p=shortest([rng.randrange(-2*r,2*r+1) for i in range(4)],n)
                if mag(p)>=r//2:break
            if trial%2==0:q=shortest([-a for a in p],n)
            else:q=shortest([-a-2*rng.randint(-step//4,step//4) for a in p],n)
            # choose the same positive coordinate-wise parity levels for both endpoints
            a=tuple(level+((p[i]-level)%2) for i in range(4))
            def path(x):
                ret=[x];x=list(x)
                i=max(range(4),key=lambda j:abs(x[j]))
                for j in [k for k in range(4) if k!=i]+[i]:
                    while x[j]!=a[j]:
                        dx=max(-step,min(step,a[j]-x[j]));assert dx%2==0
                        x[j]+=dx;ret.append(tuple(x))
                return ret
            P=path(p)+path(q)[-2::-1]
            assert P[0]==p and P[-1]==q and len(P)<1300
            assert all(mag(x)>=level for x in P)
            assert all(max(abs(u-v) for u,v in zip(x,y))<=step for x,y in zip(P,P[1:]))
            check+=1
    return check
if __name__=='__main__':
    check_pins(Path(sys.argv[1]));toy();sliding();k=paths()
    print(f"PASS: 5 Git pins; symmetric-to-asymmetric exterior PSD minor; 4 exact alternating triples; disjoint-ball predictor chain; zero-alternating/high-standard seam; 9 sliding parity channels; {k} macroscopic paths. No Wilson transmission rate tested.")
