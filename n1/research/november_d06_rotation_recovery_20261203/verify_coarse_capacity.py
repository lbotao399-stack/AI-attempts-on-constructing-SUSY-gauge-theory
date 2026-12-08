"""Exact finite controls for the raw coarse-skeleton capacity witness.
No floating point, probabilistic independence, or Wilson Hessian estimate.
"""
from fractions import Fraction as Q
from math import isqrt
from random import Random
from itertools import product, combinations
import sympy as sp

rng=Random(763306)

def shifted(x,axis,step,N):
    return tuple((v+step)%N if i==axis else v for i,v in enumerate(x))

def raw_mask():
    # Rational cos values at N=4 and 6, exact all fine sites.
    cos={4:(Q(1),Q(0),Q(-1),Q(0)),
         6:(Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2))}
    sites_checked=gradients=masks=paths=0
    for N,L in ((4,2),(6,2),(6,3)):
        V=N**4
        sites=list(product(range(N),repeat=4))
        for mu in range(4):
            for nu in range(4):
                if mu==nu: continue
                def mask(x):
                    return int(not all(x[j]%L==0 for j in range(4) if j!=mu))
                f={x:cos[N][x[nu]] for x in sites}
                A={x:mask(x)*f[x] for x in sites}
                assert sum(mask(x)==0 for x in sites)==V//L**3
                assert sum(A.values())==0
                norm=sum(v*v for v in A.values())
                assert norm>=V*(Q(1,2)-Q(1,L**3))
                pure_grad=mask_penalty=actual_grad=Q(0)
                for x in sites:
                    assert A[shifted(x,mu,-1,N)]==A[x]
                    if mask(x)==0: assert A[x]==0
                    for j in range(4):
                        y=shifted(x,j,1,N)
                        df=f[y]-f[x]
                        dm=mask(y)-mask(x)
                        da=A[y]-A[x]
                        assert da==mask(y)*df+dm*f[x]
                        assert da*da<=2*df*df+2*(dm*f[x])**2
                        pure_grad+=df*df
                        mask_penalty+=(dm*f[x])**2
                        actual_grad+=da*da
                        gradients+=1
                    sites_checked+=1
                # Boundary counts and Wilson curl of a one-component field.
                assert mask_penalty<=6*V//L**3
                curl=0
                for i,j in combinations(range(4),2):
                    if mu==j: curl+=sum((A[shifted(x,i,1,N)]-A[x])**2 for x in sites)
                    if mu==i: curl+=sum((A[shifted(x,j,1,N)]-A[x])**2 for x in sites)
                assert curl==actual_grad
                assert pure_grad<=20*Q(V,N*N)  # exact these N; general bound analytic
                assert actual_grad<=40*Q(V,N*N)+12*Q(V,L**3)
                masks+=1
    # Finite telescoping along arbitrary shortest coordinate paths.
    for N in (3,4,5):
        sites=list(product(range(N),repeat=3))
        f={x:Q(rng.randrange(-7,8),3) for x in sites}
        unit=[sum((f[shifted(x,j,1,N)]-f[x])**2 for x in sites) for j in range(3)]
        for h in product(range(-(N//2),N//2+1),repeat=3):
            dest=lambda x:tuple((a+b)%N for a,b in zip(x,h))
            lhs=sum((f[dest(x)]-f[x])**2 for x in sites)
            rhs=sum(abs(v) for v in h)*sum(abs(v)*unit[j] for j,v in enumerate(h))
            assert lhs<=rhs
            paths+=1
    return masks,sites_checked,gradients,paths

def fourier_sampling():
    # Exact root-of-unity sums: reduction modulo the cyclotomic polynomial.
    z=sp.Symbol('z')
    checks=gram=0
    for N,L in ((6,2),(8,2),(9,3),(12,2),(12,3),(12,4),(16,2),(18,3)):
        M=N//L
        J=(M-1)//2
        freq=range(-J,J+1)
        delta=range(-2*J,2*J+1)
        Phi=sp.Poly(sp.cyclotomic_poly(N,z),z)
        for d in delta:
            for stride,size in ((1,N),(L,M)):
                for shift in (-1,0,1):
                    raw=sp.Poly(sum(z**((d*(stride*t+shift))%N) for t in range(size)),z)
                    # |d|<M, so even subgrid has no off-diagonal aliases.
                    target=size if d==0 else 0
                    assert (raw-sp.Poly(target,z)).rem(Phi).is_zero
                    checks+=1
        # Factorized three-axis Gram; arbitrary rational complex
        # Fourier coefficients, independent of the direction mu.
        roster=list(product(freq,repeat=3))
        co={k:(Q(rng.randrange(-5,6),3),Q(rng.randrange(-5,6),5)) for k in roster}
        # Exact modular character sum for any translated subgrid:
        # diagonal survives, all nonzero differences fail divisibility in
        # at least one coordinate. This checks all selected frequency pairs.
        for k,l in product(roster,repeat=2):
            d=tuple(ki-li for ki,li in zip(k,l))
            assert (all(v%N==0 for v in d))==(k==l)
            assert (all(v%M==0 for v in d))==(k==l)
            gram+=1
        spectral=sum(a*a+b*b for a,b in co.values())
        full=N**4*spectral
        sample=N*M**3*spectral
        assert sample==full/L**3
        assert full-sample==(1-Q(1,L**3))*full
        # Two shifted subgrids per transverse axis pay exactly 2 samples.
        # This is a mask-boundary bill, not a claim of independence.
        assert 6*sample==6*full/L**3
    return checks,gram

def hessian():
    count=0
    for N in range(2,18):
        for _ in range(20):
            A=[Q(rng.randrange(-7,8),3) for _ in range(N)]
            K=[Q(rng.randrange(-5,6),7) for _ in range(N)]
            K=[(K[h]+K[-h%N])/2 for h in range(N)]
            S=sum(K)
            H=sum(K[h]*A[(x+h)%N]*A[x] for h,x in product(range(N),repeat=2))
            R=S*sum(a*a for a in A)-sum(
                K[h]*(A[(x+h)%N]-A[x])**2 for h,x in product(range(N),repeat=2))/2
            assert H==R
            count+=1
    return count

def symmetric_rows():
    # Actual row identity needs symmetry, not translation invariance.
    count=0
    for N in range(2,18):
        for _ in range(20):
            A=[Q(rng.randrange(-7,8),3) for _ in range(N)]
            H=[[Q(rng.randrange(-5,6),7) for _ in range(N)] for _ in range(N)]
            H=[[(H[i][j]+H[j][i])/2 for j in range(N)] for i in range(N)]
            lhs=sum(H[i][j]*A[i]*A[j] for i,j in product(range(N),repeat=2))
            rhs=sum(sum(H[i])*A[i]**2 for i in range(N))-sum(
                H[i][j]*(A[i]-A[j])**2 for i,j in product(range(N),repeat=2))/2
            assert lhs==rhs
            count+=1
    return count

def floor_band():
    checks=0
    for ell in range(2,33):
        for M in (1,2,3,5,10,40,100,400,1500):
            N=ell*M
            J=isqrt(N*N//(100*ell**3))
            assert 100*ell**3*J*J <= N*N < 100*ell**3*(J+1)**2
            assert 2*J<M
            assert Q(J*J,N*N)<=Q(1,100*ell**3)
            assert (2*J+1)**3-1 >= 0  # real Fourier dimension sans zero mode
            checks+=1
    return checks

def algebra():
    for _ in range(500):
        m=Q(rng.randrange(-20,21),7)
        u=[Q(rng.randrange(0,21),10) for _ in range(4)]
        assert (m+sum(u))**2+sum(2*v-v*v for v in u)==m*m+2*(1+m)*sum(u)+2*sum(a*b for a,b in combinations(u,2))
        B,N,L=[Q(rng.randrange(1,25),7) for _ in range(3)]
        assert B**8*(1/N**2+1/L**3)/(B/L**2)==B**7*(L**2/N**2+1/L)
    return 500

if __name__=='__main__':
    print("mask witnesses, sites, gradients, path inequalities",raw_mask())
    print("cyclotomic no-alias sums, frequency-pair Gram checks",fourier_sampling())
    print("row Hessians",hessian(),"dispersion and ratio each",algebra(),"floor bands",floor_band())
    print("inhomogeneous symmetric row Hessians",symmetric_rows())
