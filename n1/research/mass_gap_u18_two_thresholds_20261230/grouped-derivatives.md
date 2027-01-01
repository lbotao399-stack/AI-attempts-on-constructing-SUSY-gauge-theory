# A contact comparison at every weight

The earlier [quartic calculation](quartic-order.md) works for arbitrary
coefficients through weight twelve. There is another option at all weights
if we can choose the ordinary renormalization in a particular subspace.

**Conclusion.** Fix a period and a finite set of labels. At every
sufficiently fine cutoff the ordinary and corrected ordered, centered
correlations agree exactly for *every* word in these labels, with arbitrary
smearing functions. The cutoff works for all lengths at once. The two
maps use the same lattice, signed law and normalization. In particular,
[`Wick.bridge`](SectorGap/BlockBridge.lean) proves `ContactIsLower`
with zero derivative loss.

**Hypothesis.** The eventual condition [`Wick.Support`](SectorGap/BlockBridge.lean)
is imposed separately for each period and label. For every test derivative
index the ordinary coefficient must lie in the span of words described
below. For the selected programme the set of labels is `OneMap.homogeneous`.

## Which words qualify

Take any pair of gluinos in a word. There must be a permutation of the
four axes in which the two derivative strings are each a concatenation of
constant blocks, allowing length zero. For example, $00133$ and $113$
work with order $0123$. The pair $01,10$ fails. A single gluino is
unrestricted, as are all curvature factors. Different pairs in one word
can use different permutations. This condition only concerns contractions
*inside* one field. There is no sorting of different insertions in a
correlation.

## Why the link dependence cancels

At a common site, let $D_d$ be the product of centered covariant
differences for the string $d$, including the seam. Let $C$ be charge
spin with the site and color deltas. Write $a_\mu,b_\mu$ for the
multiplicities in $d,e$. For a qualifying pair and
$a_\mu+b_\mu<n$ separately on every axis,
[`Blocks.contact_box`](SectorGap/AxialBlocks.lean) gives

$$
(D_d C D_e^{\mathsf T})_{ij}
 = C_{ij}\prod_\mu (-1)^{b_\mu}r_{a_\mu+b_\mu}(0,0).
$$

The proof uses the recursion in [AxialReturn](SectorGap/AxialReturn.lean),

$$
r_0(p,q)=\mathbf 1_{p=q},\qquad
r_{k+1}(p,q)=\tfrac12(r_k(p+1,q)-r_k(p,q+1)).
$$

Strip the last common axis first. Each earlier shift preserves that
coordinate. The closing block is therefore evaluated at equal
coordinates. Equal forward and backward shift powers cancel with their
links and seam signs. Unequal powers have zero entry since there cannot
be a winding. Transposition contributes the right-hand sign. Repeat
with the remaining axes. [AxialSandwich](SectorGap/AxialSandwich.lean)
proves the reduction inside the matrix product. This argument never
commutes two covariant differences in distinct directions.

## The counterterm

[BlockPolynomial](SectorGap/BlockPolynomial.lean) constructs a linear
map $B$ on free words in lattice units. It fixes the empty word and acts
recursively by

$$
B(pw)=pB(w)+\partial_p B(w).
$$

The contraction $\partial_p$ deletes a gluino $q$ with the coefficient
in the matrix identity, multiplied by $-1$ for each earlier gluino.
It vanishes on curvature letters. The contraction acts on the entire
already corrected tail. This retains all multiple contractions and
does not permute the surviving letters. Subwords still satisfy the
pair condition. [BlockSite](SectorGap/BlockSite.lean) identifies ordering
after this correction with the original product in the exterior algebra
for each link configuration. [BlockGauge](SectorGap/BlockGauge.lean)
proves covariance of the correction under the actual adjoint action.

Let $S_b$ multiply weight $w$ by $a^{bw/2}$, with spacing $a>0$.
The [physical transform](SectorGap/BlockDimension.lean) is

$$
S_1\,\mathrm{clean}\,B\,S_{-1}.
$$

Here `clean` removes the coefficient of the empty word. It is the only
part lost in the site identity, and cancels when subtracting the actual
mean. [BlockWords](SectorGap/BlockWords.lean) checks this at the smeared
field level before forming ordered products. The transform preserves
the dimension bound. Each entry from weight $w$ to $v$ costs exactly
$a^{(v-w)/2}$ times a spacing-independent norm. The [coefficient
estimate](SectorGap/BlockPrices.lean) uses the finite list of input
words below the original dimension bound. This proves the original
renormalization bound with the same loss parameter. The finite list
also supplies a common threshold excluding windings as the number of
sites diverges.

## Application and limits

[`conditional_of_grouped`](SectorGap/Application.lean) keeps the two
[rational readings](ratio-windows.md), both subsequence choices and
the original outcome. After selection it takes
[`SiteMean.Grouped`](SectorGap/BlockProgramme.lean). It replaces the
residual high-weight contact estimate by `Support` and uses the
corrected ordered map and its own means throughout. The remaining
conditions include the filled-cell, reflection, many-field, rotation,
flux and Ward estimates for this prescription. The ordinary map must
still fit the selected drive. The [symmetric lift](jet-representatives.md)
gives an ordinary scheme with this support for every classical
coefficient, with the other physical estimates still to prove on it.

[Finite checks](check_contacts.py) compare 1,578 matrix entries using
integer arithmetic, including all 24 axis orders and a one-axis walk
through ten steps. The independent walk count gives zero for odd length
and $(-1)^{m/2}2^{-m}\binom{m}{m/2}$ for even length $m$. The Lean
theorem uses the recursion. A further 2,056 checks in the free algebra
include curvature letters, repeated slots and twelve-gluino terms.

Two negative controls explain restrictions in the proof.

* A three-step walk can return around a cycle of size three.
* For $F=D_0D_1$ and $G=D_1D_0$ on a five-site side, compare the
  color rows at the origin. The singlet
  $\sum_a(\langle F_a,F_a\rangle-\langle F_a,G_a\rangle)$
  vanishes at identity links and equals $3842688/6250000$ for the
  specified varying plane rotations. Thus color summation alone does
  not make a reversed pair independent of the links. This finite
  obstruction does not decide the scaling limit.
