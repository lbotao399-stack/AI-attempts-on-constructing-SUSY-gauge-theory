"""Exact checks for R124 two-pivot completion and all eight physical sectors of a
finite positive transfer. Rational arithmetic; distinct from the analytic proof."""
from fractions import Fraction as F
from math import prod
from itertools import product,combinations

def complete(r,m):
    n=len(r); u,v=sorted(range(n), key=lambda j:(abs(r[j]),j))[:2]
    d=prod(r[j] for j in range(n) if j not in (u,v))
    k=d*r[u]/r[v] if r[v] else 0
    assert abs(d)<=1 and abs(k)<=1
    t=[(0 if j==u else m[j] if j==v else m[j]*r[v]/r[j] if r[j] else 0) for j in range(n)]
    pos=[((1+k)*t[j]/F(2) if j!=u else d*m[u]) for j in range(n)]
    neg=[((1-k)*t[j]/F(2) if j!=u else -d*m[u]) for j in range(n)]
    assert all(max(abs(a),abs(b))<=abs(c) for a,b,c in zip(pos,neg,m))
    return pos,neg,v
def D(e,g):return (-1)**((e&g).bit_count()%2)
def mm(A,B):
    a,b,c,d=A;e,f,g,h=B;return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def pw(A,n):
    out=(1,0,0,1)
    for _ in range(n):out=mm(out,A)
    return out
def tr(A):return A[0]+A[-1]
G=range(8)
def check():
    num=0; shifted=0
    # Check distinct real and imaginary profiles using cross products (sesquilinearity).
    B=5; seq=[F(-1),F(-1,2),F(0),F(1,2),F(1)]; m=[F(x,7) for x in (2,-3,5,11,-7)]
    n=[F(x,3) for x in (-2,5,3,-9,4)]
    for r in product(seq,repeat=B):
        a,b,_=complete(r,m); aa,bb,_=complete(r,n)
        for i,j in combinations(range(B),2):
            h=prod(x for l,x in enumerate(r) if l not in (i,j))
            assert a[i]*aa[j]-b[i]*bb[j]==m[i]*n[j]*h
            num+=1
        signs=[-1,1,-1,-1,-1]
        r1=[x*y for x,y in zip(r,signs)]; m1=[x*y for x,y in zip(m,signs)]
        a1,b1,v=complete(r1,m1)
        assert a1==[signs[v]*x for x in a] and b1==[signs[v]*x for x in b]
        shifted+=1
    # A genuine positive, strictly injective, center-translation invariant toy thermal transfer
    # on two wall values times F2^3. K_gg' positive as well as every Fourier block. Pathwise
    # individual r may nevertheless have either sign or vanish (mark jets are native on edges).
    tests=0; observed=set(); n_zero=0
    for seed in range(2):
        B=6
        def K(a,b,g):
            if a==b: return (150+17*a if not g else 0)+8+((g+a+seed)%4)
            return 10 + D(1,g)*2-D(3,g)*3+D(6,g)*4 + seed*D(7,g)
        def f(a,b,g):return 3*g-5+(a+b)*(g%3-3)+seed
        A=[]; H=[]; Z=[]
        for e in G:
            mat=lambda fn:tuple(sum(D(e,g)*fn(a,b,g) for g in G) for a,b in product(range(2),repeat=2))
            A.append(mat(K));H.append(mat(lambda a,b,g:K(a,b,g)*f(a,b,g)))
            x,y,z,w=A[e];assert x>0 and y==z and x*w>y*z
            Z.append(tr(pw(A[e],B)))
        tw=[sum(D(e,z)*Z[e] for e in G) for z in G]
        assert min(tw)>0 and sum(tw)==8*Z[0]
        J=list(combinations(range(B),2))
        S=[[F(0) for _ in J] for e in G]
        for path in product(range(2),repeat=B):
            pairs=list(zip(path,path[1:]+path[:1]))
            z=[sum(K(a,b,g) for g in G) for a,b in pairs]
            for e in G:
                r=[F(sum(D(e,g)*K(a,b,g) for g in G),zj) for (a,b),zj in zip(pairs,z)]
                m=[F(sum(D(e,g)*K(a,b,g)*f(a,b,g) for g in G),zj) for (a,b),zj in zip(pairs,z)]
                observed.update((x>0)-(x<0) for x in r); n_zero+=int(r.count(0)>=2)
                plus,minus,v=complete(r,m)
                for jx,(i,j) in enumerate(J):
                    S[e][jx]+=prod(z)*(plus[i]*plus[j]-minus[i]*minus[j])
        for e in G:
            for jx,(i,j) in enumerate(J):
                d=j-i
                jet=tr(mm(mm(mm(H[e],pw(A[e],d-1)),H[e]),pw(A[e],B-d-1)))
                assert S[e][jx]==jet
                # Full-Z normalization, no inverse individual flux weight needed.
                assert F(S[e][jx],sum(Z))==F(Z[e],sum(Z))*F(jet,Z[e])
                tests+=1
        assert sum(Z[e] for e in G)==tw[0]
    assert observed=={-1,0,1} and n_zero
    print(f'PASS {num} exhaustive signed bilinear pairs, {shifted} reference-sign changes, {tests} all-sector true trace jets, {n_zero} path/character multiple-zero cases; all exact.')
if __name__=='__main__':check()
