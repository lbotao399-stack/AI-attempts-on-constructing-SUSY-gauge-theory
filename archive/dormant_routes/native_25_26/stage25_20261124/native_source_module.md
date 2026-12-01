# Uniform source coefficients after native fine-Majorana integration

**24 November 2026.** This theorem concerns the same native gapped
Dirac block as the full heat-renormalized determinant estimate. It
retains all coarse Grassmann variables and every fermion source. It
does not divide by the massless coarse Pfaffian. Its output is a local
effective density, not a bound on normalized correlations after the
remaining gauge and coarse-fermion integration.

## 1. Common operator hypotheses

Use unit gauge cells, all four spinor components and the full adjoint
color representation. The operators are the existing covariant average
`B`, its site rows `B_i`, and

$$
L=\not D+2B^\dagger B,\qquad G=L^{-1},\qquad
D=2\mathbf1-4BGB^\dagger.
\tag{1}
$$

Keep the physical admissibility domain fixed as in the existing
block-gap and heat proofs. On this domain `||G|| <= M`, with `M`
independent of the lattice periods. The companion determinant theorem
uses a larger reconstruction domain only for analytic continuation.
Its nearby chart gap follows by bounded perturbation around each
original admissible background; throughout that chart one may use
`2M` in place of `M` in the bounds below. No global gap on the larger
reconstruction domain and no change of the physical measure are
assumed. The fine
Majorana covariance is `G C^(-1)`, where `C` is the unitary
charge-conjugation matrix and the full transpose makes `CL` skew.

We use the established local bundle comparison only to identify nearby
operators on one Hilbert space. It fixes the principal differential
symbol and does not discard any modes or require a topologically
trivial background. The local original-link maps and their derivatives
through any fixed order have bounded support and uniformly bounded
norms on that domain. Their finite dependence comes from the
reconstruction paths, fixed smooth weights and the common spectral
contour. The covariant average is differentiated with the connection.

Here are the precise bounds needed below, with a sufficiently enlarged
fixed radius `R`:

- Every `B_i` and its derivatives have input support in the radius-`R`
  neighborhood of `i`.
- A derivative of `B_i` in a list of original links is zero unless
  every link midpoint lies within `R` of `i`.
- A nonempty derivative of `L` has both arguments supported within
  `R` of its first differentiated link. It is zero unless all other
  link labels lie within `2R` of that label.
- The norms of derivatives through order `r` are at most `b_r` for
  an average row and `w_r` for a nonempty derivative of `L`.
- Between any two of these support neighborhoods, the localized
  inverse has norm at most `g_* exp(-lambda distance)`.

The constants are uniform in volume. The last bound follows from the
existing conjugation estimate for `L`; the finite support enlargement
is absorbed into `g_*`. No trace ideal is needed for a source
coefficient. One or both endpoints may also be specified `L^2`
test-spinor rows with the indicated support. Their nonzero derivatives
must then be included among the endpoint bounds. A sum over an extra
family of source endpoints requires a bounded number, or bounded
weighted density, per lattice site; otherwise only the estimate for
each fixed endpoint is asserted. The arbitrary-source-count bound in
Section 2 instead uses the explicitly displayed weighted source norm.

## 2. A factorial-free bound for every fine-fermion moment

Let `f_1,...,f_(2n)` be arbitrary `L^2` test spinors, without any
restriction of spinor or color entries. The normalized gapped Gaussian
expectation of the corresponding ordered `2n` smeared fields is the
Pfaffian of the skew matrix with entries
`f_i^T G C^(-1) f_j`. Odd moments vanish. Its modulus satisfies

$$
\boxed{
\left|\operatorname{Pf}
 \bigl[f_i^TGC^{-1}f_j\bigr]_{i,j=1}^{2n}\right|
\le M^n\sqrt{\det[\langle f_i,f_j\rangle]_{i,j=1}^{2n}}
\le M^n\prod_{j=1}^{2n}\|f_j\|_2.}
\tag{2}
$$

The inner product in the Gram determinant is the usual Hermitian
`L^2` inner product. The first pairing inside the Pfaffian is bilinear,
as required by the Majorana action.

For proof, regard the test spinors as the columns of a map from
`C^(2n)` into the complete spinor Hilbert space. On its top exterior
power, the determinant of the paired matrix is a matrix element of
the `2n`th exterior power of `GC^(-1)`. Its operator norm is at most
`M^(2n)`. The squared norms of both exterior test vectors equal the
Gram determinant (complex conjugation leaves that determinant real
and unchanged). Therefore the determinant modulus is at most
`M^(2n)` times the Gram determinant. The identity `Pf^2=det` proves
the first inequality. The Gram determinant bound proves the second.

This avoids the factorial from estimating each Wick pairing
separately. It is valid when some test spinors are linearly dependent;
both sides of the first inequality then vanish.

There is an explicit source coefficient norm. For finitely many test
spinors and nonnegative weights `rho_j`, sum the absolute ordered
moment coefficients over all even subsets, multiplying the coefficient
for a subset by its product of weights. Equation (2) bounds this sum by

$$
\boxed{
\sum_{I:\ |I|\ \mathrm{even}}
 \left|\operatorname{Pf}[f_i^TGC^{-1}f_j]_{i,j\in I}\right|
 \prod_{i\in I}\rho_i
\le\cosh\!\left(\sqrt M\sum_j\rho_j\|f_j\|_2\right).}
\tag{3}
$$

Indeed the elementary symmetric polynomial of degree `k` in positive
numbers is at most the `k`th power of their sum divided by `k!`.
Summing over even `k` gives the displayed hyperbolic cosine. Thus the
coefficient bound is uniform for any number of sources whose displayed
weighted norm is bounded. A source on every site with nonvanishing
uniform size has an extensive norm; no volume-independent bound on
that extensive source is asserted.

The proper-time auxiliary cutoff of the existing construction changes
only the scalar gapped determinant. The conditional Gaussian
covariance and all bounds (2)--(3) are unchanged. This statement does
not assume an arbitrary discretization of the continuum Dirac
operator has the same gap.

## 3. Original-link derivatives of the local source kernels

The source kernel connecting two rows is `B_i G B_j^dagger`. Its
derivatives include both endpoint maps and the full inverse. For a
list of `r` labelled original-link derivatives, take every ordered
partition of that labelled list into

`I_0, I_1, ..., I_k, I_(k+1)`,

where the endpoint lists may be empty and every internal list is
nonempty. Repeated link labels remain distinct derivative positions.
Repeated inverse differentiation gives the exact identity

$$
\partial_{e_1}\cdots\partial_{e_r}(B_iGB_j^\dagger)
=\sum_{k=0}^r\ \sum_{\rm ordered\ partitions}
(-1)^k
(\partial_{I_0}B_i)G(\partial_{I_1}L)G\cdots
(\partial_{I_k}L)G(\partial_{I_{k+1}}B_j^\dagger).
\tag{4}
$$

For `k=0` there is one inverse and no internal derivative. All
derivatives are ordinary commuting coordinate derivatives in the
exponential link chart of the companion theorem. They are not ordered
left-invariant Lie derivatives at a repeated link. At the common
origin they are the specified mixed directional derivatives. Formula (4) follows by the product rule and
`partial G=-G(partial L)G`, including the derivative of every factor.

Let `tau(i,j,e_1,...,e_r)` be the minimum total length of a tree
joining the indicated site centers and link midpoints in periodic
Euclidean distance. The union of site centers and link midpoints lies
in the half-integer lattice. Consequently

$$
\sum_y e^{-\lambda d(x,y)/2}\le
\left(\frac{1+e^{-\lambda/8}}{1-e^{-\lambda/8}}\right)^4
\equiv D_*.
\tag{5}
$$

The sum can include either site labels or positively oriented link
labels. Choose

$$
n_R=4\bigl(2\lceil 2R+1\rceil+1\bigr)^4,
$$

which bounds the number of relevant links within `2R` of an anchor.
For the displayed order `r`, let `b_*` bound the endpoint derivatives
of orders zero through `r`, and let `w_*` bound the nonempty derivatives
of `L` of orders through `r`. These can be enlarged to be at least one.
Then for each fixed root site `i`,

$$
\boxed{
\begin{aligned}
&\sum_j\sum_{e_1,\ldots,e_r}
 e^{\lambda\tau(i,j,e_1,\ldots,e_r)/2}
 \|\partial_{e_1}\cdots\partial_{e_r}(B_iGB_j^\dagger)\|\\
&\quad\le
e^{\lambda Rr}
\sum_{k=0}^r(k+2)^r b_*^2 w_*^k g_*^{k+1}
 D_*^{k+1}n_R^{r-k}.
\end{aligned}}
\tag{6}
$$

This explicitly specified bound holds through order six, and through
any other fixed order for which the local input derivatives are
bounded. It is independent of the periods and of the number of fine
fermion modes.

To prove (6), choose the first derivative label in each internal list
as its anchor. There are `k` such anchors. All `r-k` remaining link
labels lie in one of the endpoint or anchor neighborhoods, and hence
have at most `n_R` possibilities each. The inverse factors in (4)
give a path from `i` through these anchors to `j`. Joining the
remaining labels to that path costs at most `2Rr`, so half the
exponential path decay pays for the tree weight at cost
`exp(lambda Rr)`. Sum the `k` anchor labels and final site in path
order using (5), giving `D_*^(k+1)`. The number of assignments of
`r` labelled derivatives to the `k+2` lists is at most `(k+2)^r`.
The norms of the remaining local factors give exactly the other
factors in (6). This proof overcounts some empty internal lists and
repeated labels, which only enlarges the upper bound.

The same argument bounds source-to-retained-field and two-source
kernels by replacing their endpoint rows. For a family with at most
`J` endpoints of the prescribed row norm per site, the sum over the
final endpoint has the additional factor `J`. For one fixed extra
source endpoint no such sum or factor is needed. The same statement
with the total weighted row norm at each site handles a weighted
family. No inverse of `D` appears.

## 4. The effective output and its zero modes

In the existing normalized Gaussian block, complete the fine
Majorana square while retaining the entire coarse field `chi`.
The fine field has conditional mean `2GB^dagger chi` and fluctuation
covariance `GC^(-1)`. With the same left-source convention as the
existing source identity, an external fine source `eta` contributes

$$
\eta^T(2GB^\dagger\chi)
-\frac12\eta^TGC^{-1}\eta
$$

to the logarithm of the effective density. Its remaining pieces are
the scalar `log W(L)` and the complete coarse quadratic form

$$
-\frac12\chi^T C(2\mathbf1-4BGB^\dagger)\chi.
\tag{7}
$$

The field-independent block normalization is exactly the one in the
existing `Pf(2C)` Schur identity. It neither affects the estimates nor
licenses a division by `Pf(CD)`.

At derivative order zero, the weighted row bound for the complete
coarse kernel is `2+4 b_0^2 g_*D_*`; the first term is its identity
part.
For every positive derivative order it is four times the right side
of (6). The linear mixed-source kernel has the same bound with factor
two. The fine fluctuation source coefficients have (2)--(3) and the
localized derivative estimates just proved.

Thus a reusable output consists of:

1. the full heat-renormalized scalar determinant with the rooted
   derivative norm supplied by the companion theorem, including its
   first four actual-link Taylor degrees;
2. the untruncated coarse quadratic kernel and its rooted derivative
   norms (6);
3. all conditional Gaussian source coefficients with (2)--(3), their
   mixed source kernels and their local link derivatives.

Each statement uses the same inner-admissibility domain, gap and
local maps; choose the smaller of the finitely many radii and decay
rates when combining the bounds. This is a genuine output of the
fine-fermion integration on every admissible background. A zero mode
of `D` remains a coarse Grassmann variable. Saturating it with a source
is handled by the same polynomial, and the formulas remain valid
where the source-free coarse Pfaffian vanishes.

## 5. The boundary of the theorem

These estimates do not bound the normalized integral after the
coarse zero modes and the fluctuating gauge links have been integrated.
In particular, they do not lower-bound the two near-zero spectral
expectations in `sector_mass_matching.md`. They also do not prove
that the remaining gauge integration preserves the input gap or
locality assumptions at a new physical scale.

The contribution beyond the existing Schur identity is the explicit
volume-independent source coefficient norm, the all-link rooted
derivative norm for source and coarse kernels, and the verified
matching of those inputs with the full determinant module. A full
joint gauge-and-fermion renormalization induction remains open.

## 6. Exact algebraic certificate

`verify_native_sources.py` independently checks the finite algebra
used by this module, with exact rational and Gaussian-rational
arithmetic:

- six complex test-spinor Gram/Pfaffian inequalities, from two through
  twelve sources, and a linearly dependent family;
- all 128 even subsets of an eight-source family in the weighted
  coefficient norm;
- all 28 mixed Taylor coefficients through total degree six for a
  two-parameter matrix inverse with genuinely quadratic dependence of
  both the operator and the endpoint averages, comparing the ordered
  inverse expansion with an independent adjugate/determinant quotient;
- all 64 coefficients of the retained coarse and external-source
  polynomial in an exactly gapped fine Gaussian whose complete coarse
  kernel is zero. Its source-free coarse integral is zero, while its
  specified saturated two-source coefficient is exactly `-6`.

The last case verifies the signs of the mean and covariance terms in
Section 4 and the absence of a hidden division by the coarse
Pfaffian. The example is a finite algebraic block, not a claimed
physical gauge background. The certificate does not prove the
analytic gap, local reconstruction estimates, or volume-uniform
inequalities; those are the hypotheses and arguments of Sections
1--4 and their pinned native inputs.
