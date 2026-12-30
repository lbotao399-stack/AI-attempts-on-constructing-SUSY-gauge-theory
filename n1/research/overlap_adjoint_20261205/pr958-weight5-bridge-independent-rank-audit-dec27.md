# Independent exact weight-five comparison rank and grading audit

Input 945scope's proposal pr958-weight5-comparison-bridge-dec27.md, older source 887396f0de5db114c2be7fd4cd506b53b65eb821 §1, Columns 0af3494e8e99bbc22130965f8848da43fbe0af50 (6), and Breaking 0992360b2935d173f30409d694a615f25f76e188 proof of (15). No repository edits or grade. This audits finite algebra and discrete grading, not underlying old fixed-ratio analytic extension.

The exact free first curvature jet has raw dim 24. Bianchi rank 4 gives 20 (as old stencil (1)), and additional Maxwell rank 4 gives 16. The spinor first and symmetric second jets have raw dims 16,40; Dirac equation and its derivative have ranks 4,16 respectively, leaving 12,24. Independently these are Spin(4) modules (3/2,1/2)+(1/2,3/2) for DF, (1,1/2)+(1/2,1) for DX, (3/2,1)+(1,3/2) for D²X. Invariant bilinears use the unique color δ; because X slots are odd, ∇X·∇X uses the exterior, not symmetric square. The invariant triple FXX uses ε and hence the symmetric square of the spin-index X space. The free quotient splits by letter number and derivative multidegree, with no mixing among these four classes. Thus raw counts (120,120,160,60) → (96,66,96,60) and total 318. V4 raw dim21+64=85 gives dim21+48=69 after Dirac, V3 dimension 6. The free symbol quotient is precisely the on-shell local jet polynomial space in these dimensions under earlier Field equations theorem; this does not assume an interacting free field. Interacting EOM can mix lower-symbol and FXX rows without changing rank under that theorem.

Profile rows correspond via integration by parts to derivatives of the local field: v on ∂^γ f equals (-1)^|γ|(∂^γ v) on f, at the same total engineering weight. This is not quotienting ordinary total derivatives to zero. Since γ=0 includes all local forms, the augmented total-five block 60+340+460=860 has quotient dimension 318, total-four block 24+85=109 has quotient dimension 69 and total-three dim6 is unchanged. Whole even-particle coordinate space 975→393; odd total-weight block 866→324, null dimension542; even total-weight109→69, null dimension40. This independently agrees with the proposal and differentiates profile coordinates from the physical local quotient.

Exact rank script (executed independently, no external checker dependence):

```python
import itertools as I, sympy as s
from sympy import Matrix, zeros, eye
i=s.I
P=[Matrix([[0,1],[1,0]]),Matrix([[0,-i],[i,0]]),Matrix([[1,0],[0,-1]])]
G=[s.BlockMatrix([[zeros(2),-i*p],[i*p,zeros(2)]]).as_explicit() for p in P]+[s.BlockMatrix([[zeros(2),eye(2)],[eye(2),zeros(2)]]).as_explicit()]
assert all(G[a]*G[b]+G[b]*G[a]==2*int(a==b)*eye(4) for a in range(4) for b in range(4))
planes=list(I.combinations(range(4),2)); F1=list(I.product(range(4),planes))
def F(a,b,c):
 if b==c:return zeros(1,24)
 r=zeros(1,24)
 r[0,F1.index((a,tuple(sorted((b,c)))))]=1 if b<c else -1
 return r
B=Matrix.vstack(*[F(a,b,c)+F(b,c,a)+F(c,a,b) for a,b,c in I.combinations(range(4),3)])
M=Matrix.vstack(*[sum((F(a,a,b) for a in range(4)),zeros(1,24)) for b in range(4)])
X1=Matrix.hstack(*G)
pairs=list(I.combinations_with_replacement(range(4),2))
X2=s.BlockMatrix([[sum((G[a] for a in range(4) if tuple(sorted((a,b)))==pair),zeros(4)) for pair in pairs] for b in range(4)]).as_explicit()
assert (B.rank(),Matrix.vstack(B,M).rank(),X1.rank(),X2.rank())==(4,8,4,16)
assert G[0]*G[1]*G[2]*G[3]==s.diag(1,1,-1,-1)
assert 6*16+12*11//2+4*24+6*4*5//2==318
```

The signed inversion grading is exactly available in Breaking proof (15): rotation by -1 acts on X± by common sign times ±1, on each derivative by -1; number of minus spinor slots plus number of derivatives conserved modulo 2 at fixed particle parity. Charge is conserved modulo 4. For even k, lift sign cancels, F parity positive, and h=d+k_-≡w−q/2 modulo2, with w=2n+3k/2+d including profile derivatives and q=k_+-k_- mod4. Since quarter-turn chiral phase (-1)^{q/2} exists on even k, combined inversion×discrete-chirality acts as (-1)^w. This holds on source stencils and derivative profiles, including normalized positive unit changes. Symmetry equivariant readings (or averaged choice within the fixed finite symmetry) preserve blocks at every finite cutoff. Both charges covered; no need continuous U(1)_R. Scalar terms separately centered. In Columns (6), w'+|α−γ|≤w and γ≤α implies w'+|α|≤w+|γ|. Therefore V3 is invariant, and on its odd-total quotient every retained column/row has total5. Convert profile unit ρ to a by the homogeneous endpoint factors, so the product of child/inverse maps as required in the forward direction has cost L^{4−5} per step up to pre-ratio constants. The largest V3 coefficient can be large, but choosing a quotient complement containing V3 means null projection kills it exactly (no assumption that moving N is a fixed subspace). This is the real gain versus allowing total4 nulls. Free algebra and inversion selection accepted. The old controlling pair/flat-window/same-support estimate remains a separate analytic conditional input; this audit does not establish it or prove physical Q1/NP correction.