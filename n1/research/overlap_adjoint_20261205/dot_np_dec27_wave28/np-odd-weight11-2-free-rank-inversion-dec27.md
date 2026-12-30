# Independent free local quotient and exact inversion grading at odd weight 11/2

Purpose: determine whether the weight-five comparison argument generalizes algebraically to odd weights 7/2, 9/2, 11/2. This only establishes finite-jet data and symmetry selection. The requisite old top-11/2 analytic mark transport and source comparison have not been established.

Let the free independent jets of F at derivative order 0,1,2 have dimensions 6,16,30. They are (1,0)⊕(0,1), (3/2,1/2)⊕(1/2,3/2), and (2,1)⊕(1,2) respectively. Before Maxwell equations but after Bianchi, curvature derivative jets have dimensions 6,20,45. At order two, the symmetric derivative tensor has 10×6=60 raw components. Differentiated Bianchi has rank 15 (not 16; one d² identity); jointly with differentiated Maxwell rank 30. The free gluino derivative jets of orders 0,1,2 have dimensions 4,12,24 (raw 4,16,40) from independent Dirac and differentiated Dirac ranks 4 and 16.

Weight 7/2: invariant F·X, 6×4=24 raw/free.

Weight 9/2: F·DX 96→72, DF·X 80→64, εXXX Sym³ spin index dim20 unchanged. Thus raw 196, free156.

Weight 11/2:
* F·D²X: 240→144.
* DF·DX: 320→192.
* D²F·X: 180→120.
* εFFX: 60→60, because antisymmetric color requires Λ² of the six **bosonic** curvature labels, tensor four spinor labels.
* εXXDX: 160→120, because two odd X factors contracted with antisymmetric color require Sym² of the four X labels, tensor DX. The derivative factor is a distinct jet type.
Sum raw 960, free 636. These five letter/jet multidegrees are independent at the free level. There are no additional monomials: odd particle parity means 1 or 3 gluinos (5 gluinos already exceed weight); with 1 gluino, at least one curvature for gauge invariance, giving either one curvature and two derivatives or two curvatures; with 3 gluinos one derivative is required. All color invariants use δ or ε; no new higher generators appear. Interacting noncommuting ordered derivatives are reduced by the curvature commutator into the listed cubic types. Actual lattice raw spanning and EOM deformation rank are separate supplier hypotheses.

For profile-augmented top-11/2 local coordinates, integration by parts moves profile derivative onto the local field at equal total engineering weight (not setting the local derivative to zero). Thus:
* total7/2: 24→24.
* total9/2: 196+4×24 = 292→156.
* total11/2: 960+4×196+10×24 = 1984→636.
Full odd-particle coordinate space 2300→816. In the block where weight 11/2 lies, total7/2 and 11/2 together give raw 2008→660, null1348; other parity block 292→156, null136. Chiral charges ±1 mod4 split these dimensions equally via reflection.

Exact signed inversion selection: Breaking 0992360b2935d173f30409d694a615f25f76e188 proof of (15) gives spatial four-axis inversion lift on X± as common sign α times ±1 and every derivative as -1, with curvature even. For odd k, sign is α(-1)^{d+k_-}; discrete chirality acts by i^q for q=k_+−k_- mod4. From w=2n+3k/2+d,
  d+k_- = w−2n−k−q/2.
The combined symmetry has eigenvalue α i (-1)^{w−3/2} since k is odd. Equivalently fixed q with fixed odd parity distinguishes engineering weight modulo2. Thus 7/2 and11/2 can mix, 9/2 cannot enter their block. Lower 7/2 has no nontrivial local free null quotient, so a complement containing that lower space kills its potentially large coefficients in the moving-null projection, if actual interacting null theorem and matching hold. All profile derivatives count in total w.

Independent exact SymPy replay for D²F (executed; rank B=15, rank stacked=30):

```python
import itertools as I, sympy as s
from sympy import Matrix, zeros
planes=list(I.combinations(range(4),2))
pairs=list(I.combinations_with_replacement(range(4),2))
F2=list(I.product(pairs,planes))
def F(u,a,b,c):
 if b==c:return zeros(1,60)
 r=zeros(1,60)
 r[0,F2.index((tuple(sorted((u,a))),tuple(sorted((b,c)))))]=1 if b<c else -1
 return r
B=Matrix.vstack(*[F(u,a,b,c)+F(u,b,c,a)+F(u,c,a,b) for u in range(4) for a,b,c in I.combinations(range(4),3)])
M=Matrix.vstack(*[sum((F(u,a,a,b) for a in range(4)),zeros(1,60)) for u in range(4) for b in range(4)])
assert (B.rank(),Matrix.vstack(B,M).rank())==(15,30)
assert 6*24+16*12+30*4+15*4+10*12==636
```

Earlier pr958-weight5-bridge-independent-rank-audit-dec27.md independently supplies full first curvature/first and second spin jet rank checks. No score, lattice source transport claim, or physical Q-action claim.