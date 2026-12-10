"""Additional exact cross-check of the R129 covariant sandwich and pressure averaging.
These finite fixtures do not establish a uniform analytic bound by themselves."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
HERE=Path(__file__).resolve().parent

def pin(name,sha):
    candidates=[HERE/name,HERE.parent/"r128_leads"/"flat_replay"/name,HERE.parent/"r96_research"/name]
    if name=="sobolev_review.md":
        candidates.append(HERE/"actual_sobolev_r96_review.md")
    for p in candidates:
        if p.is_file():
            b=p.read_bytes()
            if hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==sha:return
    raise FileNotFoundError((name,sha))

def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def adj(a):return list(map(list,zip(*a)))
def ds(a):return [[v if j==i else F(0) for j in range(len(a))] for i,v in enumerate(a)]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def prodm(*args):
    a=args[0]
    for b in args[1:]:a=mm(a,b)
    return a
def house(v):return [[F(i==j)-F(2*v[i]*v[j],sum(z*z for z in v)) for j in range(len(v))] for i in range(len(v))]
def gram():
    cnt=0;neg=0;strict=0
    for i,j,k in product(range(3),repeat=3):
        R=house([1,2+i,1]);U=house([2,2+j,-1]);V=house([1,-1-k,2])
        # L=A^{-1/2}. B a general, genuinely nonnormal contraction for lift;
        # in the compressed variant the second B is positive semidefinite.
        L=prodm(R,ds([F(1,2),2+i,F(3,2)]),adj(R));Ainv=mm(L,L);Ainv2=mm(Ainv,Ainv)
        for B in (prodm(U,ds([F(1,2),-1,F(2,3)]),V),prodm(U,ds([F(1,2),1,F(2,3)]),adj(U)),[[0,-1,0],[1,0,0],[0,0,F(1,4)]]):
            G=prodm(L,B,L)
            for vv in ([0,0,3],[-1,2,0],[2,3,-4],[1,1,1]):
                h=ds(vv);S=prodm(L,h,L)
                # Genuine signed second-log trace, not Tr X*X; identity first.
                lhs=tr(prodm(G,h,G,h));cyc=tr(prodm(B,S,B,S));assert lhs==cyc
                hs=tr(prodm(S,S))
                assert abs(lhs)<=hs and hs<=tr(prodm(Ainv2,h,h))
                if lhs<0:neg+=1
                if hs<tr(prodm(Ainv2,h,h)):strict+=1
                assert hs<=sum(abs(v)*Ainv[z][z] for z,v in enumerate(vv))**2
                cnt+=1
    assert neg>0 and strict>0
    return cnt,neg,strict

def lattice():
    # Reciprocal square of A; use exact max-shell counts on the even centered
    # torus and the same denominator c|j/N|²+1/beta as the analytic bound.
    n=0;worst=F(0)
    for en in range(2,9):
        N=2**en
        for eb in range(1,en+1):
            beta=F(4**eb);tot=beta**2/F(N**4);near=F(0)
            for ell in range(1,N//2+1):
                cnt=min(N,2*ell+1)**4-min(N,2*ell-1)**4
                z=F(cnt,N**4)/(1/beta+F(ell**2,N**2))**2
                tot+=z
                if ell<=F(N,2**eb):near+=z
            assert near<=81 and tot<=beta**2/F(N**4)+200*(1+eb)
            worst=max(worst,tot/(1+eb));n+=1
    return n

def pressure():
    # Pressure with p''=1_[u,v], p' continuous, twice-integrated spike. The
    # shifted homogeneous pressure integral is obtained from its exact cubic
    # primitive; intervals translated across either endpoint are included.
    cnt=0;edge=0;unatt=0
    for a in [F(-7,5),F(-1,4)]:
        b=a+F(3,4)
        for tu,tv in [(-4,-2),(-2,0),(-1,1),(0,1),(0,4),(2,3),(3,4),(4,7)]:
            u=a+F(tu,4);v=a+F(tv,4)
            hp=lambda x:x if x>0 else F(0)
            p=lambda x:(hp(x-u)**2-hp(x-v)**2)/2
            pr=lambda x:(hp(x-u)**3-hp(x-v)**3)/3/2
            for t in [F(i,12) for i in range(-9,10)]:
                q=pr(b+t)-pr(a+t)-pr(b)+pr(a)-t*(p(b)-p(a))
                assert 0<=q<=t*t*(v-u)/2 # integrate p'' via positive shifted triangles
                if q==t*t*(v-u)/2 and q>0:unatt+=1
                if 0<q<t*t*(v-u)/2:edge+=1
                cnt+=1
    assert edge and unatt
    return cnt,edge

if __name__=="__main__":
    pin("actual_scalar_source_entropy.md","ef917c7b875f30f4472b435d31505faea48424c1")
    pin("compressed_gibbs_heatbath.md","69cec95f49d52927e6a12e564e7cd27e2de68d43")
    pin("sobolev_review.md","2bd23678a515f096c9ea632c9e8154470646583c")
    a,b,c=gram();l=lattice();p,e=pressure()
    print(f"PASS: 3 frozen inputs; {a} noncommuting lift/compact form-sandwich and dense/sparse trace checks ({b} negative Hessian kernels, {c} strict weighted traces); {l} four-dimensional periodic square-resolvent shell sums; {p} fixed-profile shifted-pressure spike integrals ({e} strict edge cases).")
