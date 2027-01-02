# Exact actual stationary adjoint color projector at fixed geometric label

The current fresh candidate ActualExplicitCanonicalStationaryBankJan02
states in its comment that normalized color covariance projection is
applied before physical graph H averaging, but the actual body of
actualExplicitPhysicalGraphAverage passes the raw tensor C directly.
Per-label gauge covariance of the true D protected source needs this
property for each fixed geometric/spin/endpoint/marked-link tuple,
not merely the complete summed matrix. A genuinely measured stationary
tensor should already have it by global color covariance of the
whole actual stationary germ and the previous generated tensors;
that induction is still source-level. Here construct the exact
finite normalized projection and explicit actual raw bank adapter,
which fixes every such invariant tensor. This removes an unconstrained
generic raw coefficient premise on the fresh candidate, with no new
physical integral or color draw.

## 1. Correct tensor action

At every fixed original spatial labels i,j,args and spin pair, treat
B_{ab;c1...ck} as a complex tensor on k+2 copies of the real
three-dimensional adjoint SO(3) representation. The output matrix
acts from b to a, and the marked curvature slots contract with
input adjoint vectors. The desired covariance is f(Ov)=Of(v)O^T,
so B transforms as a tensor with all k+2 indices by O (real
orthogonality identifies input duals). The old normalized Haar
color-average source ActualOldStationaryColorHaarCommonPrice432
uses exactly this action with input u^-1 and output conjugation.
No per-field or per-color path relabel is introduced.

## 2. Rank three (one curvature)

A rank-three invariant tensor is necessarily a multiple of epsilon.
A π rotation about each coordinate axis flips the other two,
so a nonzero component has equal parity of multiplicities of the
three colors. The total three forces all to be odd, hence each
color occurs once. A signed permutation with determinant+1
transforms the three distinct colors with product of signs equal
to the permutation sign. Thus the tensor is alternating and
T_{abc}=λ ε_{abc}. The converse is determinant invariance.
The real epsilon tensor has squared norm 6. Therefore the
orthogonal projection of arbitrary complex raw T is
    P1(T)_{abc}=ε_{abc} (sum_{i,j,k} ε_{ijk} T_{ijk})/6.
This is exactly normalized Haar projection onto invariants,
not merely a positive estimate.

## 3. Rank four (two curvatures)

The same π rotations require all multiplicities even (total four).
Thus only all-four-equal and two+two components survive. Proper
signed permutations make the all-four value A independent of
color, and make the two+two component depend only on which
pairing of the four index positions is equal, with three values
B1,B2,B3. Consider a rotation sending e1 to (e1+e2)/sqrt 2.
By multilinearity and parity,
    T(e1,e1,e1,e1) = (2A+2(B1+B2+B3))/4,
hence A=B1+B2+B3. The tensor is therefore the linear
combination of the three invariant real pairings
    d1=δ_ab δ_cd,
    d2=δ_ac δ_bd,
    d3=δ_ad δ_bc.
The converse is exact orthogonality of O.
Their Gram matrix G has diagonal 9 and off-diagonal 3;
G=6 I+3 J (J is the 3×3 all-ones matrix).
G^{-1}=I/6-J/30. Thus the actual normalized projector is
    P2(T)=sum_{i,j} d_i (δ_ij/6-1/30) <d_j,T>.
It is self-adjoint and idempotent, with fixed space exactly
SO(3) invariants. For the complex tensor product space the
pairings are real, so the contractions are the Hermitian
inner products without a conjugation on T.

Normalized Haar average over SU2 adjoint is the orthogonal
projection on the same space (unitary action, invariance and
normalization of compact Haar). Thus both explicit operations
equal the original normalized color projection exactly. These
finite formulas also retain the actual sign convention of the
output block: no epsilon sign assumed for an individual marked
orientation before the actual geometric path is evaluated.

The l1 norm cost is uniformly finite independent of sizes,
physical root, or L. For P1 each input component contributes
at most six absolute output components with coefficient
1/6, so sum|P1 T|<=sum|T|. For P2 each pairing has nine
nonzero positions. Each coefficient contraction satisfies
|<d_j,T>|<=sum_{index in pairing j}|T|. The absolute column
sum of G^-1 is 2/15+2/30=1/5, so
   ||P2 T||_1 <= 9/5 sum_j |<d_j,T>|
               <=27/5 ||T||_1.
This is a fixed-dimensional constant paid once at each
actual complete color projection, not at every depth of the
homogeneous shadow (where exact invariance fixes it).

## 4. Exact actual pathwise meaning

For a canonical actual measured graph label, all based
curvature loops begin at the same first physical site i,
including opposite orientation and true winding. A physical
site gauge h transforms each curvature vector by O(h_i)
and the final endpoint transport by O(h_i) U_path O(h_j)^T.
Contracting the full color tensor Pk(B) first, the curvature
matrix transforms by O(h_i) · O(h_i)^T using the invariance
proved above. Their matrix product therefore transforms
exactly as an endpoint block. Original signed-axis/Hermitian/
reality pushes are fixed spin/spatial intertwiners commuting
with real color rotations, and adjoint just swaps endpoints.
The same statement holds after each normalized channel
average, with its geometric labels retained. Thus this is
per-label covariance of the entire block needed before the
selected exterior color component is exposed in D.

Actual measuredFirst/Second should already be fixed by these
projections: the whole true stationary physical source at
globally rotated coarse potential has the covariantly
rotated full graph, with its same gauge/tree source and
previous invariant graph. At flat, the first derivative in
each independent physical link color basis transforms as
rank-three tensor; after the exact complete firstState
subtraction the second derivative transforms rank-four.
Global color rotation fixes spatial/route/endpoint/spin
labels, so the invariance is at each fixed spatial tensor
entry, stronger than summed covariance. The bare graph
is zero, so this inductive property is compatible with
the actual chronology. It still requires the exact
source-level global covariance of actual full stationary
minimizer and signed path workers before claiming measured
projection=id in native. Adding the projector to the
fresh pre-fit candidate makes the per-label gauge covariance
explicit for even a generic intermediate stored tensor.
If this changes an unverified measured tensor, full physical
leading Taylor equality and the actual fit must be re-tightened;
do not retrofit an existing fitted history.

No score or assertion of full native replay.
