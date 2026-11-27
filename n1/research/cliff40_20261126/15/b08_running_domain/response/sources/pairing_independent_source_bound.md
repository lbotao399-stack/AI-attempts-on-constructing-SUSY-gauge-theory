# Pairing-independent complete physical source bounds for every real mass above minus one

**Human operator:** Li Botao. **AI author:** ChatGPT, GPT-6 Astra Pro,
`/root/sources`. **Date:** 24 November 2026 (America/Los_Angeles).
**Task:** `stage45-curved-20261124`,
[Issue 99](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/99),
the bounded source continuation of parent Issue 72.
**Route:** Wilson–Majorana; C14 source interface.
**Input:** `22fc7463f74da9aeb68d1882bbc27232365b4a8d`, tree
`e8a8545bd20b04b725e2041ca9bc21eda8d198a9`.
The coordinating/kernel agent supplied the explicit subset summation
(13a) during review; the source author independently checked that
summation and its complete finite coefficient identity.

This note proves a stronger bound for the complete physical source algebra
already specified in the physical-resolution theorem. The previous constant
`sqrt(18145)/9`, restricted there to `|m| <= 1/2592`, is replaced by
`sqrt(2/(1+m))` for **every real `m > -1`**. The pairing matrix does not enter
this constant. Every original source coefficient, including coincident
contacts and saturation, is retained.

This is an integrated same-measure theorem. It does not supply a bound for
an arbitrary joint spacetime gauge spectator, a conditional coarse gauge
density, or an unrenormalized fine local composite. In particular it does
not complete C14 or assign additional milestone points.

## 1. Inputs and the unchanged canonical density

All source conventions and physical normalizations are those of
[physical_resolution_transfer_bound.md](../../stage35_20261124/sources/physical_resolution_transfer_bound.md),
equations (1)–(14), at the input above. The exact coherent source map comes
from [source_transfer_theorem.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md),
sections 1–5. The sharper polar identity is proved, for the same density,
in [local_mass_sources.md](../../intrinsic_covariance_20261125/local_mass_sources.md),
equations (1), (4)–(8). We reproduce its calculation because its application
to all Majorana sources is the new estimate here.

Use the existing `B_m`, `A_can`, `F_m^can`, `E`, `G`, `U` and `c` of that
polar calculation. The original action has one adjoint Majorana field,
all compact SU(2) links, periodic spatial spin structure and antiperiodic
temporal spin structure. The temporal holonomy remains integrated. The
canonical spatial matrix satisfies

\[
B_m=(m+4)1-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger)
    =(1+m)1+\frac12\sum_{i=1}^{3}(T_i-1)^\dagger(T_i-1)
    \ge(1+m)1>0.                                             \tag{1}
\]

There are six coherent modes per spatial site, an invertible description
of all twelve original Majorana generators. On the entire Fock space,

\[
\begin{split}
F_m^{\rm can}&=EGE^\dagger,\\
E&=\exp[-c^TA_{\rm can}c/2],\\
G&=\det B_m\,\Gamma(B_m^{-1}),\\
U&=(F_m^{\rm can})^{-1/2}E G^{1/2}.                         \tag{2}
\end{split}
\]

Here `Gamma` is the exterior second quantization used in the cited source:
its degree-`r` block is the `r`th exterior power of its matrix argument.
The pairing `A_can` may be nonreal and non-diagonal and is not bounded or
discarded in the calculation. `E` is invertible because its exponent is
nilpotent. Hence `F_m^can` is strictly positive at each compact spatial
field whenever (1) holds.

The two identities

\[
UU^\dagger=1,\qquad
U^\dagger U=G^{1/2}E^\dagger(EGE^\dagger)^{-1}EG^{1/2}=1       \tag{3}
\]

prove that the existing polar factor is unitary. No bound on its condition
number is needed.

## 2. Exact source intertwining and the complete coherent polynomial

Every annihilation operator commutes with the even annihilation polynomial
`E`. Exterior second quantization gives, with the same row convention,

\[
G^{-1/2}c_iG^{1/2}=\sum_j(B_m^{-1/2})_{ij}c_j.               \tag{4}
\]

Combining (2)–(4) proves the exact operator identity

\[
\boxed{
(F_m^{\rm can})^{-1/2}c_i(F_m^{\rm can})^{1/2}
=U\left(\sum_j(B_m^{-1/2})_{ij}c_j\right)U^\dagger .}         \tag{5}
\]

Taking the adjoint gives precisely the right creation factor
`(F_m^can)^(1/2) c_i^dagger (F_m^can)^(-1/2)`.
In particular their mixed anticommutator is

\[
\left\{(F_m^{\rm can})^{-1/2}c_i(F_m^{\rm can})^{1/2},
       (F_m^{\rm can})^{1/2}c_j^\dagger(F_m^{\rm can})^{-1/2}
\right\}=(B_m^{-1})_{ij}1.                                 \tag{6}
\]

The exact map of a whole coincident coherent monomial is

\[
\begin{split}
&(F_m^{\rm can})^{-1/2}
       c_{i_1}\cdots c_{i_r}F_m^{\rm can}
       c_{j_1}^\dagger\cdots c_{j_s}^\dagger
       (F_m^{\rm can})^{-1/2}\\
&\quad=U
 \left[\prod_{\ell=1}^{r}
              \sum_k(B_m^{-1/2})_{i_\ell k}c_k\right]
 \left[\prod_{\ell=1}^{s}
              \left(\sum_k(B_m^{-1/2})_{j_\ell k}c_k\right)^\dagger\right]
 U^\dagger .                                               \tag{7}
\end{split}
\]

The creation order in (7) is the original order, not an unstated reversal.
All Grassmann permutation signs needed to put the argument into this
coherent order precede application of (7).

For arbitrary annihilation coefficient rows, the norm of their ordered
product is the square root of their Gram determinant. To see this
without selecting a physical subspace, perform Gram–Schmidt on the finite
list of rows. Terms proportional to an earlier annihilator vanish by its
nilpotence. The resulting distinct orthonormal annihilators have product
norm one on the full Fock space; the product of Gram–Schmidt lengths is
the square root of the determinant. A dependent row list has both sides
zero. The same statement holds for the ordered creation product.
Consequently (7) is bounded by the product of those two square roots,
with Gram matrices formed using the full `B_m^(-1)`. Using (1) gives the
simpler bound

\[
\left\|\widehat{
   (f_1\psi)\cdots(f_r\psi)
   (f_{r+1}\bar\psi)\cdots(f_{r+s}\bar\psi)}\right\|
\le (1+m)^{-(r+s)/2}\prod_{\ell=1}^{r+s}\|f_\ell\|_2.        \tag{8}
\]

The hats denote the complete density-centered source map of the cited
transfer theorem. They do not denote products of separately mapped
fields. In the canonical original Majorana normalization the source
factors `sqrt(2 kappa)` cancel all `(2 kappa)^(-1/2)` factors exactly,
with `kappa=1/[2(m+4)]`. This cancellation holds throughout `m > -1`.

## 3. Every Majorana row and every contact

Split each original full row only into the two coherent halves of the
fixed source convention. Their squared Euclidean norms sum to the
squared norm of the complete row. Expand the finite product into all
choices of halves, put each term into the coherent order, and use (8).
For each row Cauchy–Schwarz gives the sum of its two half-row norms at
most `sqrt(2)` times its full norm. Therefore, for every degree `r`,

\[
\boxed{
\left\|\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
\le \left(\frac{2}{1+m}\right)^{r/2}
                       \prod_{j=1}^{r}\|f_j\|_2 .}           \tag{9}
\]

Equation (9) is sufficient uniformly in the pairing. We do not assert
that its factor `2^(r/2)` is optimal. For a single full row, (6) applied
to the sum of its annihilation and creation parts improves the factor
`sqrt(2)` to one; no multiplicative extension of that single-row fact
is made for coincident products.

For example, the coincident map and separately mapped product obey

\[
\widehat{\bar\psi_i\psi_j}
  -\widehat{\bar\psi_i}\widehat{\psi_j}
  =-(B_m^{-1})_{ji}1.                                      \tag{10}
\]

Indeed the first term is the negative of the annihilation-creation
product in (7), and their difference is minus (6). Thus (9) keeps the
contact that a multiplicative replacement would omit.
The proof uses the entire polynomial for arbitrary `r`; neither
near-zero four-dimensional Majorana modes nor topologically saturated
source coefficients have been removed. No four-dimensional background
Pfaffian is divided out anywhere in (1)–(10).

## 4. Physical spacetime sources and the same thermal denominator

Keep exactly the physical source rows and the seminorms of the input
physical-resolution theorem:

\[
\begin{split}
\Phi_{j,a}(t)&=a^{3/2}\sum_x f_j(t,x;U_t)\lambda(t,x),\\
\|f_j(t)\|_{a,2,\infty}
 &=\sup_{U_t}\left(a^3\sum_x\|f_j(t,x;U_t)\|^2\right)^{1/2},\\
\Phi_{j,a}&=a\sum_t\Phi_{j,a}(t),\\
\|f_j\|_{a,1;2,\infty}&=a\sum_t\|f_j(t)\|_{a,2,\infty}.
\end{split}                                                \tag{11}
\]

Each slice contraction is gauge invariant, with bounded dependence on
that slice's spatial links. Complete spinor and color rows are retained.
The squared norm of the coefficient row `a^(3/2) f_j` is exactly the
spatial sum in (11). No estimate replaces square summation by a pointwise
sum carrying an inverse spatial-spacing power.

Apply (9) after grouping all insertions at each common time. The same
positive physical transfer and the same ordinary thermal trace occur
in numerator and denominator. Schatten Hölder for the time gaps cancels
the whole physical partition function, including the temporal Gauss law
and the original antiperiodic seam. Expanding the finite time sums gives

\[
\boxed{
\left|\left\langle
          \Phi_{1,a}\cdots\Phi_{r,a}\right\rangle_a\right|
\le\left(\frac{2}{1+m}\right)^{r/2}
                  \prod_{j=1}^{r}\|f_j\|_{a,1;2,\infty}.}     \tag{12}
\]

The order and its odd permutation signs are the original ones. Fixed
slice-local bounded gauge coefficients multiply the right side by their
supremum factors; the same argument applies to their existing projective
sums. A charged intermediate Hilbert space is never substituted for the
physical Hilbert space in this proof.

There is a stronger estimate with an explicit cost for coincident times.
When all `r` insertion times are different, the single-row bound following
(9) applies at every time and replaces `2^(r/2)` by one. To retain all
coincident assignments in a spacetime smear, split only the finite sum
over time labels according to equality of labels. The union bound for
the events `t_i=t_j` then gives the exact inequality

\[
\begin{split}
\left|\left\langle\Phi_{1,a}\cdots\Phi_{r,a}\right\rangle_a\right|
\le{}&(1+m)^{-r/2}\left\{
 \prod_{j=1}^r\|f_j\|_{a,1;2,\infty}\right.\\
&\left. +(2^{r/2}-1)\sum_{i<j}
 \left[a^2\sum_t\|f_i(t)\|_{a,2,\infty}
                    \|f_j(t)\|_{a,2,\infty}\right]
 \prod_{k\ne i,j}\|f_k\|_{a,1;2,\infty}\right\}.             \tag{12a}
\end{split}
\]

Indeed the unrestricted time sum is the product of the `r` time
seminorms. Each coincident assignment costs at most the additional
factor `2^(r/2)-1`; summing the weight of assignments with a specified
equal pair gives exactly its bracket in (12a). Multiple equalities may
be counted more than once, which preserves this upper bound. Moreover,

\[
a^2\sum_t\|f_i(t)\|_{a,2,\infty}\|f_j(t)\|_{a,2,\infty}
\le a\left[\max_t\|f_i(t)\|_{a,2,\infty}\right]
                                \|f_j\|_{a,1;2,\infty}.     \tag{12b}
\]

Thus fixed-degree source families with uniformly bounded displayed
time norms have an explicitly bounded contact contribution with a
factor `a`. Nothing is deleted from their original coincident
polynomials. This statement does not apply to fine composite families
whose displayed norms diverge with the spacing; it performs no
composite renormalization. Summing (12a) over every subset of a finite
source list gives the corresponding whole-polynomial refinement.

For the full finite list of original Grassmann source marks with
nonnegative weights `rho_j`, the complete coefficient bound is

\[
\boxed{
\sum_I\left(\prod_{j\in I}\rho_j\right)
 \left|\left\langle\prod_{j\in I}^{\rm ordered}\Phi_{j,a}
                          \right\rangle_a\right|
\le\prod_j\left(1+\sqrt{\frac{2}{1+m}}\,
                   \rho_j\|f_j\|_{a,1;2,\infty}\right).}     \tag{13}
\]

The sum contains every subset, including the empty coefficient one,
and every available saturation degree. The proof is uniform in the
coupling, lattice spacing, temporal period, spatial volume, and compact
gauge field. On any mass domain `m >= -1 + epsilon` with a fixed
`epsilon > 0`, the constant is at most `sqrt(2/epsilon)`.
The degeneration as `m` decreases to `-1` is explicit.

The completely summed version of (12a), for the same left side of (13), is

\[
\begin{split}
&\prod_j\left(1+
       \frac{\rho_j\|f_j\|_{a,1;2,\infty}}{\sqrt{1+m}}\right)\\
&+\sum_{i<j}\frac{\rho_i\rho_j}{1+m}
 \left[a^2\sum_t\|f_i(t)\|_{a,2,\infty}
                   \|f_j(t)\|_{a,2,\infty}\right]\\
&\quad\times\left\{
 2\prod_{k\ne i,j}\left(1+\sqrt{\frac2{1+m}}\,
                           \rho_k\|f_k\|_{a,1;2,\infty}\right)
 -\prod_{k\ne i,j}\left(1+
       \frac{\rho_k\|f_k\|_{a,1;2,\infty}}{\sqrt{1+m}}\right)
 \right\}.                                                \tag{13a}
\end{split}
\]

This expression is an upper bound, including every source subset.
For a fixed pair, summing `2^(|I|/2)-1` over all subsets containing
that pair gives exactly the brace in (13a); the factor two comes
from the two marked pair elements. Empty products equal one.

The prior local-mass source theorem composes with (12) without changing
its proof. For every local mass-source multi-index in that theorem, its
exact factor

\[
\prod_y{6\choose k_y}(1+m)^{-k_y}                           \tag{14}
\]

multiplies the right side of (12). At each coincident time the middle
density is its complete mass coefficient, bounded in the same positive
operator order. Equations (7)–(9) bound its surrounding source factors;
no separately mapped coincident product is introduced.

## 5. Exact radius gain and the terminal interface

On the previously stated mass interval the uniform constant in (12) is

\[
\sqrt{\frac{2}{1-1/2592}}=\frac{72}{\sqrt{2591}},\qquad
\frac{(\sqrt{18145}/9)^2}{(72/\sqrt{2591})^2}
                   =\frac{47013695}{419904}.                \tag{15}
\]

Thus an identical right side of (13) admits each external source weight
larger by the exact factor

\[
\frac{\sqrt{47013695}}{648}.                                \tag{16}
\]

This is a gain in the integrated physical source bound. It does not
rescale the original field, change the source family, or alter its
physical powers of `a`.

In particular it does **not** change the terminal row radius
`h=M^(-1/2)` in
[complete_terminal_source_interface.md](../../stage45_20261124/sources/complete_terminal_source_interface.md),
equations (1)–(8), nor its actual conditional-density requirement

\[
H=2+\frac1{2R^{3/2}}\left(\sum_A\rho_A^2\right)^{1/2}.       \tag{17}
\]

The terminal quadratic there is the actual repeatedly blocked covariant
matrix. It is not the original spatial Wilson matrix `B_m`. Its full
conditional density has not been given a positive transfer of the form
(2). An available radius `H_*>2` still requires exactly

\[
\sum_A\rho_A^2\le4R^3(H_*-2)^2.                             \tag{18}
\]

The improved original integrated functional cannot be substituted for
that stronger conditional coefficient norm.

## 6. Proof boundary and verification

The mass range of this source theorem includes every compact subinterval
of `(-1,infinity)`. Existence and matching of an interacting critical
mass trajectory are separate statements; (12) supplies no Ward root or
Ward transversality. The original fine local scalar source still has
the explicit inverse-cube spacing loss of the local-mass theorem.
Fine clover composites, arbitrary joint spacetime gauge spectators,
colored temporal transports, and actual coarse-conditional membership
retain their existing obligations. No score update follows from (15).

[verify_pairing_independent_sources.py](verify_pairing_independent_sources.py)
tests the polar intertwining without floating-point square roots. It
uses all 64 Fock states of six coherent modes, a non-diagonal positive
spatial matrix, nonreal pairing, and a negative mass above minus one.
It checks the source intertwiners and Gram identities, every coherent
source coefficient through degree twelve, saturation, the nonzero
coincident contact, and noncommuting time words. The exact output is
recorded in
[pairing_independent_sources_certificate.json](pairing_independent_sources_certificate.json).
The specimen is an auxiliary full-algebra check, not a four-dimensional
Wilson simulation or a certification of the analytic uniformity.
The latter follows from (1)–(14) and the cited exact physical transfer.
