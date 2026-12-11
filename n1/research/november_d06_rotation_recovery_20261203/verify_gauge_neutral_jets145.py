"""Exact finite algebra only; continuous compact form arguments in the note."""
from pathlib import Path
from hashlib import sha1
from itertools import combinations
from fractions import Fraction as F
from random import Random
import sympy as s

root = Path(__file__).resolve().parent
pins = {
    "hodge141.md":"eea11f616385cf6e5717621754a39960232c3547",
    "gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
    "hodge_retardation142.md":"daf888b3ba1020593972701fba2d806780c8cb51",
    "weighted_vertical_band144.md":"c7207a85f39d795c2b28670874f046c64ea46e1c",
    "projector_derivative144.md":"c099ccfe9e32d06eb41ca86194e72380ab67cfb1",
    "trap_inverse_filter144.md":"76cda2b4b8ca17a345885f74b41152d0899f986c",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
}
for n,h in pins.items():
    raw=(root/n).read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==h, n

rng=Random(145)
count=0
for n in range(3,8):
    pairs=list(combinations(range(n),2))
    for m in range(1,n):
        for _ in range(6):
            while True:
                B=s.Matrix(m,n,lambda i,j:rng.randrange(-3,4))
                if B.rank()==m: break
            X=B.T; theta=X*(B*X).inv()
            Q=theta*B
            assert Q.T==Q and Q*Q==Q and B*theta==s.eye(m)
            # Exterior action in orthonormal wedge basis of ambient R^n,
            # obtained by literal contraction i_X(e_i∧e_j)=X_i e_j−X_j e_i.
            K=s.Matrix(len(pairs),len(pairs),
                lambda row,col:sum(
                    theta[pairs[row][0],a]*
                    (X[pairs[col][0],a]*(pairs[row][1]==pairs[col][1])
                     -X[pairs[col][1],a]*(pairs[row][1]==pairs[col][0]))
                    -theta[pairs[row][1],a]*
                    (X[pairs[col][0],a]*(pairs[row][0]==pairs[col][1])
                     -X[pairs[col][1],a]*(pairs[row][0]==pairs[col][0]))
                    for a in range(m)))
            def wedge2(T):
                return s.Matrix(len(pairs),len(pairs),lambda r,c:
                    T[pairs[r][0],pairs[c][0]]*T[pairs[r][1],pairs[c][1]]
                    -T[pairs[r][0],pairs[c][1]]*T[pairs[r][1],pairs[c][0]])
            Q2=wedge2(Q); P2=wedge2(s.eye(n)-Q)
            assert K.T==K and K*K==K+2*Q2 and K*P2==s.zeros(len(pairs))
            assert K==(s.eye(len(pairs))-P2)+Q2
            assert Q2.T==Q2 and Q2*Q2==Q2
            # K^2<=2K by identity 2K−K^2=I−P2−Q2, orthogonal projection.
            S=2*K-K*K
            assert S.T==S and S*S==S
            assert K.trace()==m*(n-1)
            count+=1

# Cyclic DFT uniqueness over an exact finite field; fixtures illustrate
# no alias at 2R<N, not a proof of analytic complex Fourier inversion.
p=97
dft_count=0
for N in [4,8,16,32]:
    omega=pow(5,(p-1)//N,p)
    assert pow(omega,N,p)==1 and pow(omega,N//2,p)!=1
    for R in range((N-1)//2+1):
        cs={i:rng.randrange(p) for i in range(-R,R+1)}
        vals=[sum(cs[i]*pow(omega,(k*i)%N,p) for i in cs)%p for k in range(N)]
        inv={i:sum(vals[k]*pow(omega,(-k*i)%N,p) for k in range(N))*pow(N,-1,p)%p for i in cs}
        assert inv==cs
        # Cross block polynomial with every grid zero is zero coefficientwise.
        assert all(sum(pow(omega,k*(i-j)%N,p) for k in range(N))%p == (N if i==j else 0) for i in cs for j in cs)
        dft_count+=1
    assert all((pow(omega,k*N//2,p)-pow(omega,(-k*N//2)%N,p))%p==0 for k in range(N))
# Young and relative-energy cross terms on exact rationals.
guards=0
for beta in map(F,[2,4,8,16,32,64]):
    A=beta**4
    for lam in [F(0),F(1,256),F(1,16),F(1)]:
        for rho in [F(0),F(1,10),F(1,2),F(1)]:
            # energy E=lambda^2, unknown By size m
            m=beta*lam*rho/A
            assert 2*beta*lam*m <= A*m*m+beta*beta*lam*lam/A
            e=A*m*m
            assert e <= beta*beta/A*lam*lam
            assert beta**3/A**2*lam**2 <= beta**2/A*lam**2
            assert beta**4/A**2 <= beta**2/A
            guards+=1
print(f"R145 actual source pins {len(pins)}; {count} exact rectangular non-orthogonal vertical-degree identities, {dft_count} finite-field cyclic Fourier fixtures + aliases, {guards} rational energy/scale guards. No continuum formalization.")
