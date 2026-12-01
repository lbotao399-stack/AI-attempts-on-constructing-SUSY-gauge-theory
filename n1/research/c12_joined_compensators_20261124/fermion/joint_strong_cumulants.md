# Joint strong Majorana collars with all sources retained

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT, GPT-6 Astra Pro, spectral-research subagent.
Issue 46; continuing Issue 27. Wilson–Majorana, bounded C12/C13 input.**

Immutable input: `4afe352b91ec4deee2944fc347680fc0d9c4bc6d` (PR 45).
This note replaces independent contraction of strong collars by their
joint fermionic cumulants. It does not identify those cumulants with the
connected logarithm after the correlated gauge integral. Section 6 keeps
the exact additional gauge cumulants and the reference Pfaffian ratio.

## 1. Inherited conventions and the claim

Keep `L_j`, `G_j=L_j^{-1}`, the full charge form `C`, the covariance
`G_j C^{-1}`, `Lambda`, `h`, the retained radius two, all original source
radii, and the finite-support attachment norm of
[the complete strong-source theorem](../../stage40_locality_20261124/compensator/complete_strong_source_bound.md).
The scalar multiplier written `(5)(x)` below is literally equation (5) of
[the all-compact reference theorem](../../stage40_locality_20261124/review/all_compact_curvature_gap.md).
No field normalization is changed. The symbols `i=1,...,n` label a finite
list of collars `Gamma_i`; `T` labels a spanning tree on this list and
`d_i(T)` is its number of edges incident to `i`. These are combinatorial
labels, not new physical fields.

Each factor has the declared connected collar support enlarged by every
plaquette and path in its multiplier. If a proposed collar is disconnected,
split its commuting exponential into connected factor labels before using
the connected-support conclusion. The finite-list identity itself does
not require the collars to be disjoint.

For clarity, `F_i` denotes precisely the complete, terminating polynomial

\[
 F_i(\lambda)=
 \exp\left[\frac12\sum_{x\in\Gamma_i}
                   (5)(x)\lambda(x)^TC\lambda(x)\right].       \tag{1}
\]

Before each Gaussian expectation make the original complete shift

\[
 \lambda=\xi+\sqrt3G_jQ_3^\dagger\chi-G_jC^{-1}\eta_* .       \tag{2}
\]

All fine/retained coordinates, odd original sources, and source contacts
are kept. The other Gaussian factors in the physical identity remain
outside this calculation with their original values.

Write `kappa_{G_j}(F_i:i in I)` for the conditional fermionic cumulant at
fixed compact links. Its definition, including when a scalar moment is
zero, is the finite partition formula

\[
 \kappa_{G_j}(F_i:i\in I)
 =\sum_{\pi\ {\rm partition\ of}\ I}
       (-1)^{|\pi|-1}(|\pi|-1)!
       \prod_{B\in\pi}
       \int d\mu_{G_jC^{-1}}(\xi)\prod_{i\in B}F_i(\lambda).
                                                               \tag{3}
\]

The complete even source coefficients in (3) commute. There is no
division by a collar's scalar moment or by an uncompensated Pfaffian.

The result is an exact tree identity (5), the strong all-degree estimate
(9), and the frozen-real-law rough-weight estimate (13). Their constants
do not increase with exterior volume or repeated reference depth. The
number and sizes of the specified collars occur explicitly.

## 2. Exact tree identity for the common covariance

Give every collar its own replica `xi_i`, retaining its actual site,
spin and color indices. At a symmetric scalar matrix `s` with `s_ii=1`,
the replicated Wick covariance is

\[
 \mathbb E_s\xi_{i,\alpha}\xi_{k,\beta}
          =s_{ik}(G_jC^{-1})_{\alpha\beta}.                    \tag{4}
\]

It may be degenerate; a normalized Wick functional is defined directly
by its Pfaffians and still sends one to one. The mean (2) is not
interpolated. At every off-diagonal parameter `s_ik`, covariance
differentiation acts by
`sum_(alpha,beta) (G_j C^{-1})_(alpha beta)
 partial_(xi_k,beta) partial_(xi_i,alpha)`.
These are left derivatives in the displayed order. Acting on
`xi_i,alpha xi_k,beta` gives the positive covariance entry. This fixes
the sign without changing the source convention.

For edge parameters `0<=t_e<=1`, put `s_ii^T=1`; if `i!=k`, put
`s_ik^T=min_(e on the T path from i to k) t_e`. Then

\[
\begin{split}
 \kappa_{G_j}(F_1,\ldots,F_n)
 ={}&\sum_{T\ {\rm spanning\ tree}}
       \int_{[0,1]^{n-1}}\prod_{e\in T}dt_e\;
       \mathbb E_{s^T}
       \prod_{\{i,k\}\in T,\ i<k}
       \left[
        \sum_{\alpha\in\Gamma_i,\,\beta\in\Gamma_k}
          (G_jC^{-1})_{\alpha\beta}
          \partial_{\xi_{k,\beta}}\partial_{\xi_{i,\alpha}}
       \right]
       \prod_{i=1}^nF_i(\lambda_i).                           \tag{5}
\end{split}
\]

Here `alpha in Gamma_i` includes all twelve Majorana coordinates at
each site, not just a chosen polarization. All differentiation brackets
are even and commute.

**Justification.** Apply the Brydges–Kennedy Taylor forest formula to
the polynomial expectation with covariance (4). The exact primary
reference is Abdesselam–Rivasseau,
[*Trees, forests and jungles*](https://arxiv.org/pdf/hep-th/9409094),
Theorem III.1, equation (III.2), with the minimum-along-path parameters
of Theorem II.1. A forest gives a block diagonal replica covariance on
its components. Gaussian integration then factors over these replica
components, even though the original covariance did not factor over
the physical collars. The connected partition formula (3) retains
exactly the forests with one component, which are the trees in (5).
The formula is polynomial before every external coefficient is read,
so all source coefficients are included. This is a direct application
of the published forest formula, not a new forest-formula claim.

The interpolation has positive semidefinite replica matrix. Indeed,

\[
 s_{ik}^T=
 \int_0^1
  {\bf1}_{\{i,k\ \text{ in the same component of }
                    \{e\in T:t_e\ge u\}\}}\,du.              \tag{6}
\]

Each integrand is a direct sum of all-ones blocks, and its diagonal is
one. Tensor each coefficient Gram vector of the inherited covariance
with a unit vector realizing this replica Gram matrix. Its coefficient
norm is unchanged. Consequently the coefficient-Gram bound of
[the complete compact interaction algebra, section 3](../../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md)
holds with the original `Lambda` for every `T,t,n`, including every
Taylor/support coefficient. This is the tensor argument in
Salmhofer–Wieczerkowski,
[*Positivity and convergence in fermionic quantum field theory*](https://arxiv.org/pdf/math-ph/9909002),
Lemma 8 and Theorem 3. A replica row-sum estimate, which would introduce
an unnecessary factor `n`, is not used.

## 3. Spending a field-radius reserve instead of requiring a small compensator

For any complete canonical polynomial `P`, let `partial_(alpha_d)...
partial_(alpha_1)` run over ordered lists of fine coordinates. Repeated
coordinates give zero. The original external/source radii are held
fixed. Its coefficient norm satisfies

\[
 \sum_{\alpha_1,\ldots,\alpha_d}
  \|\partial_{\alpha_d}\cdots\partial_{\alpha_1}P\|_h
                    \le d!h^{-d}\|P\|_{2h}.                 \tag{7}
\]

For a monomial of fine degree `m`, the left side contributes
`m!/(m-d)!` copies of `h^(m-d)` times its coefficient norm. The binomial
identity gives

\[
 \frac{m!}{(m-d)!}h^{m-d}
       =d!h^{-d}\binom md h^m
       \le d!h^{-d}(2h)^m.
\]

Sum over every monomial, every original mark, and every background
coefficient to prove (7). This calculation has no maximum-degree
dependent constant.

In (5), the original shift and the residual coefficient Gram bound
consume at most the inherited radius `h`. Estimate each exposed
tree covariance by its full attachment coefficient norm. Summing its
endpoint choices and applying (7) at every vertex proves

\[
\begin{split}
 \|\kappa_{G_j}(F_1,\ldots,F_n)\|_{\rm attachment;,2,\rho}
 \le{}&h^{-2(n-1)}\prod_i\|F_i\|_{2h,s}
       \sum_{T\ {\rm spanning\ tree}}
         \prod_i d_i(T)!
         \prod_{\{i,k\}\in T}
          \sup_{\alpha\in\Gamma_i,\,\beta\in\Gamma_k}
          \sum_Y e^{128a|Y|}
             \|(G_jC^{-1})_{\alpha\beta;Y}\|_s .              \tag{8}
\end{split}
\]

The attachment norm on the left charges the added covariance/source
attachments in the inherited convention; the base collar supports remain
declared explicitly. It is a fixed-list norm, before the sum over locations
of arbitrary collar families. If an exponential weight for the union of
base collar supports is required, retain that weight on the left and its
upper bound by the product of the base support weights on the right.
Formula (8) does not assert that an arbitrary collar-family sum already
has finite rooted norm.

The full exponential estimate in the original strong-source theorem,
now at radius `2h`, gives

\[
 \|F_i\|_{2h,s}
        \le\exp\left[48h^2
                  \sum_{x\in\Gamma_i}\|(5)(x)\|_s\right].
\]

The last edge factor in (8) is at most `Lambda`. Thus, for `n>=2`,

\[
\boxed{
\begin{split}
 \|\kappa_{G_j}(F_1,\ldots,F_n)\|_{\rm attachment;,2,\rho}
 \le{}&
 \exp\left[48h^2\sum_i\sum_{x\in\Gamma_i}\|(5)(x)\|_s\right]
 \left(\frac{\Lambda}{h^2}\right)^{n-1}
 (n-2)!\binom{3n-3}{n-2}.                                  \tag{9}
\end{split}}
\]

To sum the tree degrees, put `k_i=d_i-1`. A fixed degree list has
`(n-2)!/prod_i k_i!` trees by the Prüfer correspondence. Consequently

\[
\begin{split}
 \sum_T\prod_i d_i!
 &=(n-2)!\sum_{k_1+\cdots+k_n=n-2}\prod_i(k_i+1)\\
 &=(n-2)![z^{n-2}](1-z)^{-2n}
   =(n-2)!\binom{3n-3}{n-2}\le(n-2)!8^{n-1}.                \tag{10}
\end{split}
\]

The coefficient symbol in (10) is only for this finite counting
identity. The physical fields are unchanged. For `n=1` use the original
single-collar bound, which has `12h^2` rather than `48h^2` in its exponent.
The conservative `48h^2` version also holds at `n=1`.

## 4. Actual background supports and edge decay

Expand every exposed covariance and every residual coefficient Gram
vector in its inherited, genuinely supported atoms before summing.
An atom contains its endpoints and its actual connecting links. The
mean (2) retains the original `G_j Q_3^dagger` and `G_j C^{-1}` atoms,
including source endpoints and winding paths. Thus each term of (5)
has the union of the collar coefficient supports and these attachments
as its declared background support. The tree edges connect the original
collars. Residual Wick attachments and mean attachments join at their
actual field endpoints. No distant coarse-link dependence is dropped.

For example, retaining exponent `64a` instead of `128a` in each exposed
edge gives the additional factor

\[
 \sup_{\alpha\in\Gamma_i,\beta\in\Gamma_k}
 \sum_Ye^{64a|Y|}\|(G_jC^{-1})_{\alpha\beta;Y}\|_s
       \le\Lambda
             e^{-64a\,\operatorname{dist}(\Gamma_i,\Gamma_k)}.\tag{11}
\]

Every connecting support has at least the endpoint distance in sites,
which proves (11) directly from the positive-radius coefficient sum.
It is not an inference of intrinsic support from a pointwise decay
bound. Overlapping collars are allowed; their distance in (11) is zero.

This support statement is before gauge integration. Integrating a
coefficient against a coarse-background dependent gauge law can introduce
additional coarse dependence. Equation (11) alone does not remove it.

## 5. Frozen-real-law use of the simultaneous soft bad-weight bound

Take `n` distinct bad-cell labels `x_1,...,x_n` with complete collars
`Gamma_1,...,Gamma_n`. Fix the real positive lifted law appearing in
equation (17) of
[the analytic soft-partition theorem](../../stage40_locality_20261124/background/analytic_soft_partition.md).
Retain all of its hypotheses, especially `delta<=g^2`, equations (7)
and (10) there, and the positive background coefficient radius no larger
than its equation (12). Its expectation is denoted by the inherited
symbol `E`. The law is held fixed when the following coefficient norms
are taken. **Inside this expectation the fine real configuration `U`
is fixed pointwise.** Sum only the retained/original-source coefficients,
the coarse-background Taylor coefficients, and the attachment labels.
Take neither a supremum over fine `U` nor fine-link Taylor derivatives
of the soft weights. A compact supremum before the expectation would
destroy the rare-label moment and is not asserted. The stronger uniform
norm (9) bounds the pointwise norm of the conditional cumulant; the soft
weight has the pointwise coarse-coefficient norm of the cited equation
(14). Use a common radius on which these two assertions both hold.
Here `U` means the physical compact fine links, exactly as in that
soft-weight estimate. It does not mean that the relative coordinates
`u` in `U=E(bar U) exp(iu sigma/2)` are held fixed while `bar U` varies.
In particular `G_j(U)` is held fixed when it has no explicit coarse
argument. Any genuine explicit coarse argument of a source or reference
factor needs its inherited coefficient bound. No change to fixed
relative coordinates or to a pulled-back physical density is made in
(13).

Because the bad weights are scalar functions of the links, they factor
out of the conditional cumulant (3), giving exactly

\[
 \kappa_{G_j}(w_{x_i}^{\rm bad}F_i:1\le i\le n)
        =\left(\prod_iw_{x_i}^{\rm bad}\right)
                         \kappa_{G_j}(F_1,\ldots,F_n).        \tag{12}
\]

No idempotence is used. Multiply (9) by the complete bad-weight
majorants and apply the simultaneous moment bound. The result is

\[
\boxed{
\begin{split}
 &\mathbb E\left\|
       \left(\prod_i w_{x_i}^{\rm bad}\right)
                         \kappa_{G_j}(F_1,\ldots,F_n)
                          \right\|_{\rm pointwise\ coarse\ attachment;,2,\rho}\\
 &\quad\le
 \left[2^{12}e^2(eB)^{244}4^{-k}\right]^n
 \exp\left[48h^2\sum_i\sum_{x\in\Gamma_i}\|(5)(x)\|_s\right]
 \left(\frac{\Lambda}{h^2}\right)^{n-1}
 (n-2)!\binom{3n-3}{n-2},\qquad n\ge2 .                     \tag{13}
\end{split}}
\]

In the exponential use the compact uniform majorant of `(5)(x)`;
it can be taken outside `E`. In the notation and constants of the
original complete strong-source theorem this exponential is at most

\[
 \exp\left[
 2304h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2
        (12R+1)^4\sum_i|\Gamma_i|\right].                    \tag{14}
\]

This is exactly four times its original single-collar exponent. For
collars counted in complete side-three cells the coefficient `2304`
is replaced by `186624=81*2304`.

For any fixed collar size bound, (13) retains an `exp(-tau n)` factor
before its explicit tree combinatorics once

\[
\begin{split}
 k\log4\ge{}&12\log2+2+244(1+\log B)+\tau\\
 &+2304h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2
       (12R+1)^4\max_i|\Gamma_i|.                            \tag{15}
\end{split}
\]

All constants and the original small-coupling conditions must be chosen
together. Formula (15) is an explicit absorption condition, not a claim
that all scale-dependent radii already satisfy it.

Equation (13) is a literal norm estimate under the specified frozen
real law. It is valid as a test-function estimate even when `G_j` is
chosen differently from that law's reference. In that latter case it
is **not** the corresponding term of the physical reference-changed
expansion. The missing scalar change is displayed next. The bound also
does not differentiate a changing gauge probability while treating it
as fixed. No full analytic coarse-background output is claimed here.

## 6. The exact reference ratio and the remaining joint cumulants

Use `L` for the first-block lifted reference of
[the original complete physical Berezin identity, equation (13)](../../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md).
If its normalized positive lifted gauge law is used while the fermion
reference is changed to `L_j`, the fine Gaussian factor in every physical
integrand contains the exact scalar ratio

\[
                 \frac{\operatorname{Pf}(CL_j)}
                      {\operatorname{Pf}(CL)} .              \tag{16}
\]

The common `Pf C` cancels. Keep the retained Gaussian, source cross
term, source-source contact, and every other scalar compensator in
their original reference-change identity as well. If a newly normalized
lifted law is used instead, its normalization ratio is also retained.
One cannot multiply (13) by an unproved uniform bound on (16), or silently
apply the old soft moment to the new law. The scalar/reference stability
needed for that step remains open. The known connected local expansion
of the logarithm of (16) is not by itself a small integrated bound for
its exponential.

Even when the reference and real law match, the full joint cumulant
requires additional terms. Let `kappa_E` denote the usual cumulant of
even coefficient functions under the specified real gauge law, defined
by the same finite partition formula (3) with `E` replacing the Gaussian
expectation. Then the exact identity is

\[
\boxed{
 \kappa_{\rm joint}(F_1,\ldots,F_n)
   =\sum_{\pi\ {\rm partition\ of}\{1,\ldots,n\}}
      \kappa_{\mathbb E}
       \left(\kappa_{G_j}(F_i:i\in B):B\in\pi\right).}        \tag{17}
\]

The `F_i` in (17) may include their scalar soft weights and all original
source decorations. To verify (17), use commuting auxiliary label
variables `t_i` with `t_i^2=0`. The conditional moment polynomial is
`E_(G_j) prod_i(1+t_i F_i)`. Its logarithm is the sum, over nonempty
subsets `I`, of `prod_(i in I)t_i` times (3). Exponentiate that exact
conditional logarithm, average over the real law, and expand the outer
logarithm by its cumulant definition. The coefficient of `t_1...t_n`
selects disjoint nonempty blocks covering all labels. These are exactly
the partitions in (17), each once. The argument takes place in a finite
commutative even algebra with constant coefficient one; no collar
scalar inverse occurs. The auxiliary labels are then discarded.

For two collars the retained terms are already

\[
 \kappa_{\rm joint}(F_1,F_2)
 =\mathbb E\kappa_{G_j}(F_1,F_2)
  +\mathbb E\bigl[(\mathbb E_{G_j}F_1)
                   (\mathbb E_{G_j}F_2)\bigr]
  -(\mathbb E\mathbb E_{G_j}F_1)
                   (\mathbb E\mathbb E_{G_j}F_2).             \tag{18}
\]

The last two terms need not vanish when all cross-collar fermion
covariances vanish. Thus (13) controls the one-block partition in (17),
not the full joint logarithm.

Nor do simultaneous rare-label moments alone supply spatial decay for
those missing gauge cumulants. As an exact mathematical control, put a
single equally likely binary variable on an arbitrarily large lattice
and, conditional on it, draw local Bernoulli labels independently with
success probabilities `p` or `p/2`, with `0<p<=1`. For `n` distinct
sites the joint success moment is `(p^n+(p/2)^n)/2<=p^n`. Nevertheless
the covariance of labels at any two distinct sites is `p^2/16`,
independent of their distance. Its rooted spatial sum diverges with
volume. This is a counterexample to an inference from only such moment
bounds, not a counterexample to the physical Wilson law. The physical
problem still needs a connected gauge estimate with the actual
background attachments.

## 7. Exact complete 12+12-coordinate controls

The accompanying stdlib verifier keeps twelve Majorana coordinates at
each of two sites. In the same canonical charge basis used in the input
finite controls the twelve-coordinate charge form has six two-coordinate
blocks. The reference site matrix is `[[3,1],[1,3]]`, tensored with all
twelve spin-color coordinates. Its inverse under replica interpolation is
`[[3,-s],[-s,3]]/8`, `0<=s<=1`.

Each four-coordinate block has sixteen original-source coefficients.
The full source polynomial is the tensor product of the six complete
four-coordinate polynomials, with disjoint original source coordinates.
This is an exact factorization of these specified full controls, not a
restriction to one physical spinor component. The code verifies the
four-coordinate Pfaffian formula, the exposed cross-derivative identity,
and the six-factor tensor derivative. It covers all `16^6=16777216`
source coefficient identities by their `binom(21,6)=54264` tensor-factor
permutation classes, including every zero/odd class. It does not claim
to enumerate sixteen million classes explicitly.

The finite controls place the complete original sources directly in
`exp(eta^T lambda)` at the two vertices. They test the source-decorated
covariance-differentiation identity with zero fixed mean. They do not
directly replay the retained-field/source mean (2) or its contact factor.
That fixed-mean shifted representation is proved by (5) and the inherited
complete Gaussian source identity. The distinction matters because an
interpolation-dependent mean would require its own additional derivative
terms, which are not present in (5).

For compensator one at both sites, the scalar conditional moment is

\[
 \left(\frac{25-s^2}{64}\right)^6.
\]

The integral of its cross derivative from zero to one gives precisely

\[
 \left(\frac38\right)^6-\left(\frac58\right)^{12}
                    =-\frac{53037649}{68719476736}.          \tag{19}
\]

For compensator two at both sites the uncompensated site matrix at
`s=1` is `[[1,1],[1,1]]`. It is singular: the full scalar coefficient
vanishes, while the fully saturated twenty-four-source coefficient is
`(1/8)^6`. The verifier never inverts that uncompensated matrix. Positive,
singular, zero-compensator and indefinite uncompensated controls are all
kept. A final exact binary-law check verifies the nonzero second term
of (18) when conditional cross-collar fermion contractions are zero.

These checks certify their finite algebraic identities. The analytic
claims (5)–(18) are established by the stated proofs and require separate
scope review. There is no claim of C12/C13 completion, later-depth scalar
stability, an interacting continuum hierarchy, or a mass-gap theorem.

Run:

```sh
python3 -I -B n1/research/c12_joined_compensators_20261124/fermion/verify_joint_strong_cumulants.py
```
