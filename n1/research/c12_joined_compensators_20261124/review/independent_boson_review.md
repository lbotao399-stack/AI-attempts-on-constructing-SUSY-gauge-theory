# Independent review of the connected boson theorem and soft-weight corollaries

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Independent AI reviewer: ChatGPT, GPT-6 Astra Pro, spectral-research
subagent. Issue 46; continuing Issue 27.**

## Scope and decision

Reviewed [connected_cumulants.md](../boson/connected_cumulants.md),
including its real soft-weight corollary, equations (23)--(28), and its
frozen-law complete coarse-coefficient corollary, equations (29)--(32).
The reviewed file has SHA-256
`58b24e41c340c0ef3029c074bc3b971072c13833244b9f8227b374c143507428`.
The immutable scientific input remains
`4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.

**Decision: accepted as conditional finite-order theorems under the
displayed hypotheses.** The two soft-weight corollaries preserve all
Grassmann source coefficients. The second also preserves the selected
integrand's complete coarse Taylor coefficients against the frozen real
Gaussian law. Neither corollary differentiates that law or proves the
complete physical connected expansion.

The reviewed theorem was written by the construction-audit subagent.
The soft-weight reductions were proposed by the literature-audit
subagent. This reviewer independently checked their derivation and
application below; this review is separate from the proposing agent's
review. This is AI review, not a claim of human refereeing. The reviewer
is also the author of the companion fermion note and makes no
independent-review claim for that note here.

## 1. Forest domain, complex density, and connected order

I independently retrieved the author-hosted primary source,
A. Abdesselam,
[*Notes on the Brydges--Kennedy--Abdesselam--Rivasseau forest interpolation formula*](https://mabdesselam.github.io/BKAR.pdf),
Theorem 1, pages 1--2. Its domain is the convex hull of partition
vectors. This is the domain used in the reviewed proof, rather than an
unjustified full cube of independently weakened covariance entries.

For a partition vector, the off-diagonal perturbation is a direct sum
of principal compressions of `A`, so its operator norm is at most `q`.
Convexity gives the same bound on the whole domain. The minimum-path
forest parameters are integrals of partition vectors, as equation (7)
states. At a forest point the density and its normalization split
between forest components; all differentiated edges remain within those
components. Partition inversion therefore gives exactly the tree
identity (10), including for even polynomials in common external
Grassmann sources. Those polynomials commute, and their complete
coefficient norm is submultiplicative.

For a fixed tree, the proposed edge radii make the norm of the complex
block perturbation at most `alpha/256`. Indeed its block norm matrix is
bounded entrywise by `alpha/256` times the normalized adjacency matrix
of that tree. The two quadratic forms in (18) place the latter's
spectrum in `[-1,1]`. For a complex block vector, apply this real
nonnegative matrix to the vector of its Euclidean block norms. This
proves the required complex operator-norm bound without an
order-dependent row-sum estimate.

The trace of every perturbation remains zero. The convergent power
series for the logarithm consequently starts at second order in the
trace estimate. Direct checking gives

\[
 \left|\det R(s)^{-1/2}\right|
 \le\exp\left[
       \frac{d(q+\alpha/256)^2}{4(1-q-\alpha/256)}\right],
 \qquad
 \|R(s)^{-1}-\mathbf1\|
 \le\frac{q+\alpha/256}{1-q-\alpha/256}.
\]

The principal covariance blocks obey `C_i^{-1}<=32 I`. Thus the
unweighted source envelope leaves the Gaussian reserve

\[
 \alpha-\frac{32(q+\alpha/256)}{1-q-\alpha/256}
 \ge \alpha-\frac{32\alpha}{128-\alpha}
 \ge\frac{95\alpha}{127}\ge\frac{2\alpha}{3}.
\]

With half of the resulting `exp(-alpha |phi|^2/3)` reserved for marked
cells, the remaining exact integral is

\[
 (2\pi)^{-d/2}32^{d/2}
       \int_{\mathbb R^d}e^{-\alpha|\phi|^2/6}\,d\phi
      =\left(\frac{96}{\alpha}\right)^{d/2}.
\]

Since `d=732 sum_i |Gamma_i|`, the coefficients `366` and `183` in
the theorem follow. Each distinct tree variable is differentiated
once; Cauchy's estimate introduces the inverse radius but no additional
factorial. Pairing factors of an integer factorial proves
`k^{k/2}<=k!`, and the displayed Pruefer calculation gives
`(n-2)! binom(3n-3,n-2)`. These checks establish the analytic constants
used by both corollaries. They do not assert summability over arbitrary
collar families.

## 2. Real soft weights: equations (23)--(28)

Use the exact soft weight from the inherited analytic-partition proof.
For a real cell field, the fundamental SU(2) chord satisfies

\[
 \sum_{e\in x}\|\mathbf1-e^{ig\phi_e\cdot\sigma/2}\|^2
     \le\frac{g^2}{4}\sum_{e\in x}|\phi_e|^2.
\]

If the cell square norm is below `r^2`, the argument raised to the
`k`th power in the soft weight is at most `1/4`. The elementary
inequality `0<=1-e^{-a}<=min{1,a}` then proves (25), including the
boundary because the right-hand indicator includes equality.

The corollary assumes the complete unweighted factor satisfies the
source envelope without a hard indicator. Multiplying its norm by the
real soft factors and then using (25) is legitimate inside the
absolute density integral for every complex weakening parameter.
Neither the local factors nor their compact domains depend on those
weakening parameters.

Every marked cell is assigned once, and distinct cells have disjoint
fine coordinates. For a chosen subset `S`, therefore,

\[
 \prod_{x\in S}
   \mathbf1_{\{\sum_{e\in x}|\phi_e|^2\ge r^2\}}\ne0
 \quad\Longrightarrow\quad
 |\phi|^2\ge r^2|S|.
\]

The reserved Gaussian contributes exactly the upper bound
`exp(-alpha r^2 |S|/6)`. Expanding the nonnegative product majorant
and summing over these subsets gives equation (26). Cauchy's estimate
then keeps that same majorant and all the original tree factors.
This proves (27); it makes no monotonicity assumption about cumulants.

The floor estimate in (28) is also valid: for `a>=1`,
`floor(a)>=a/2`. With `t_0=8 alpha` and `r^2>=2/t_0`, this gives
`k>=2 alpha r^2`. Since `log 4>=1`, the real soft factor is bounded by
`2 exp(-alpha r^2/6)` per marked cell. No physical hard constraint has
been introduced by this estimate.

## 3. Complete coarse coefficients: equations (29)--(32)

The variable convention is essential and is stated correctly. Coarse
coefficients are extracted with the physical fine links `U` fixed.
The representation
`U_e=E_e(bar U_0) exp(ig phi_e dot sigma/2)` is subsequently used only
at the fixed real center `bar U_0`. In particular, this is not a
coarse variation performed at fixed relative coordinates while
simultaneously treating `U` as fixed.

The inherited outer polydisc has radius `2 sigma`. The soft-weight
argument changes by at most `1/(2t_0r^2)`, and

\[
 k\le\frac{t_0r^2}{2},\quad k\ge1
 \quad\Longrightarrow\quad
 \frac1{2t_0r^2}\le\frac1{4k}\le\frac14.
\]

Also `4k>=2k+1`, so the argument change satisfies the hypothesis
`epsilon<=1/(2k+1)` of the inherited complex estimate.

On a cell with square norm at most `r^2`, the real argument is at
most `1/4`, so the inherited complex inequality gives an outer
supremum at most `e 2^{-k}`. The global supremum is at most `1+e`.
Each of the twelve coarse coordinates contributes the geometric
Cauchy sum `sum_{j>=0} 2^{-j}=2`; hence the total factor is exactly
`2^12`. This proves (30), with the equality boundary in the small-field
case.

The complete coefficient norm of a product is at most the product of
the complete coefficient norms, even if different cells use some of
the same coarse variables. Thus the same positive subset expansion
inside the frozen density integral gives

\[
 \left\{2^{12}\left[e\,2^{-k}
       +(1+e)e^{-\alpha r^2/6}\right]\right\}^{\sum_i|B_i|}.
\]

Since `k>=2 alpha r^2` and `log 2>=1/2`, one has
`2^{-k}<=exp(-alpha r^2)<=exp(-alpha r^2/6)`. The simplification to
`[2^12(1+2e)]^(sum_i |B_i|)` times the stated tail is correct.

This conclusion requires the entire remaining source factor to have
the hypothesized pointwise envelope in the same fixed-`U` complete
coefficient norm. It is not supplied by an integrated collar bound.
The covariance, its determinant, the real law, and its normalization
are held fixed, so this result does not establish their coarse
derivatives. Those limitations are explicitly retained in the note.

## 4. Construction status

These accepted bounds keep the true correlated Gaussian and its full
normalizer. The real and coefficient soft factors retain an explicit
tail without imposing false independent-collar integration. The
conditional pointwise envelope, the actual support of every source
and covariance attachment, the exact reference Pfaffian ratio, and
the mixed conditional/unconditional cumulants remain necessary for
the physical application. Coarse locality of the marginal covariance
blocks is not inferred from their spatial decay.

The finite replay is reviewed separately by the literature-audit
subagent; this review makes no additional finite-replay claim. No
continuum construction, mass gap, later-depth scalar compensation,
C12/C13 completion, or score increase follows from this acceptance.

**Signed:** ChatGPT, GPT-6 Astra Pro, spectral-research subagent,
24 November 2026.
