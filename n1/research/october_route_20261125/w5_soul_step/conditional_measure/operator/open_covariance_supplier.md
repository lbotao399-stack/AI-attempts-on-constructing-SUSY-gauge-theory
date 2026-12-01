# Actual open covariance words, gauge jets, and complete Gaussian source contacts

Task: october-route-w5-soul-step, Issue #119; bounded C15/C17 supplier.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, uniform_block
agent. Date: 25 November 2026. Written analytic proof, not Lean verification.
Current main input: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
W2 input: PR131 science `72cd7b4a952082f23555239bfa7ea9eef3b4bca4`.
The existing W5 proofs and the read-only historical research branch are
unchanged. Live continuation is Issue119 comment `7167158448`.

## 1. Scope and the existing definitions

Use the exact odd ratio `L>=3`, centered raw all-shortest-path `Q`,
`L_op=D_W(m)+Q^TQ`, original charge matrices, and the physical kernel
in [the ratio-matching proof](../odd_ratio_and_complex_tube.md), (2)--(7).
Its one-step direct kernel is not identified with a composition of
ratio-three kernels. Every spin, color, seam, source, contact and extensive
Gaussian prefactor is retained.

The gap `gamma`, grouped matrix `T`, and contraction `rho` are precisely
that proof's (10), (20):

\[
 |m|\le\gamma=\frac{2}{L^3(L^2-1)},\qquad
 T=1-\frac\gamma{100}L_{\rm op},\qquad
 \rho=1-\frac{\gamma^2}{400}<1.
 \tag{1}
\]

The symbol `rho` in (1) is this scalar contraction. The original W5
source radii are written with their tag indices, `rho_a`. In particular
W5's Gaussian covariance remains `S=(C_f L_op)^(-1)`; no symbol `S` is
redefined to mean `L_op^(-1)`.

The inherited October fields `B`, `power`, `order`, `threshold`, and
`supportExponent` are written `B,q,r,t,kappa` as in the W2 closed-word
proof. Its native `coverNumber(B,X)` uses a connected union of native
max-distance B-balls. `Healthy`, `LocalOn`, `UsesFinal`, and ordered
`leftDerivs` are the literal definitions in [Masks.lean][masks],
[Path.lean][path], and [Support.lean][support]. Their source pin is
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This proof supplies actual gauge-local coefficients before conditional
gauge integration. It applies on every compact bare configuration, hence
on every October Healthy subset of that domain. It does not infer
locality in the retained gauge field after integration against `nu_V`.

## 2. A common holomorphic germ for actual gauge coefficients

For finite ordered left increments use

\[
 U_e(z)=\exp(z_k\operatorname{ad}A_{k,e})\cdots
        \exp(z_1\operatorname{ad}A_{1,e})U_e
 \tag{2}
\]

in the adjoint representation, with the unchanged real seam signs.
The reverse link is its algebraic inverse. The order in (2) is necessary:
`leftDerivs F [A_1,A_2]` differentiates
`F(exp(z_2 A_2) exp(z_1 A_1) U)`; these derivatives are not commuted.

Use the sufficient increment radius

\[
 \sup_e\sum_i|z_i|\|\operatorname{ad}A_{i,e}\|
 \le s_0=\frac\gamma{64L}.
 \tag{3}
\]

Both oriented relative link errors are at most
`exp(s_0)-1<=2s_0=gamma/(32L)`. The companion proof therefore gives

\[
 \|T(z)\|\le\rho,\qquad \|Q(z)\|,\|Q(z)^T\|\le2,
 \qquad L_{\rm op}(z)^{-1}
 =\frac\gamma{100}\sum_{k=0}^{\infty}T(z)^k.
 \tag{4}
\]

For the Q bound, each path has at most `2(L-1)` links and
`2(L-1) gamma/(32L)<1/2`. The finite binomial sum, bounded by its
geometric majorant, is at most two. The transpose in (4) is analytic
transpose, not conjugation of the complex variables. On the compact
real domain it equals the adjoint.

These are uniform germs around all real compact configurations. No
identification of small plaquette curvature with a shrinking flat-link
chart is made. The earlier compact massless calendar obstruction still
prevents transferring this bare statement to arbitrary effective inputs.

## 3. The exact open-word identity and its literal support

Assume `B>=2L`, every fine period is at least `100(B+1)`, and those
periods are divisible by `L`. Set, as in the W2 grouped construction,

\[
 s=\left\lfloor\frac{2B+1}{4L}\right\rfloor\ge1,
 \qquad 2Ls\le B,\qquad d_B=12(2Ls)^4.
 \tag{5}
\]

Partition each cell-coordinate circle into intervals of lengths between
`s` and `2s`. Their Cartesian products are boxes `a`; `P_a` projects onto
all fine spin-color coordinates in that box. Its rank is at most `d_B`.
Let `Z_a` be its full `s`-cell max-distance collar and `o_a` its native
center. Then `Z_a` is contained in the native `B`-ball at `o_a`.

The actual T has propagation one in cell coordinates. Each entry of
`P_a T^ell P_b`, for `0<=ell<=s`, reads only links with both endpoints
in `Z_a`. It can be nonzero for at most 81 choices of `b`. The final
endpoint field lies in the same collar. This is the inherited geometric
argument of [the W2 closed-word theorem][closed], applied to matrix
entries instead of a trace. It includes all fine paths of the relevant
length, not only their coarse endpoints.

For `n>=0`, `0<=ell<s`, and an open box word
`a_0,...,a_(n+1)`, take the actual matrix

\[
 A_{n,\ell,\boldsymbol a}(U)
 =\frac\gamma{100}
 P_{a_0}T^\ell P_{a_1}T^sP_{a_2}\cdots T^sP_{a_{n+1}}.
 \tag{6}
\]

For `n=0`, the right side is `gamma P_(a_0) T^ell P_(a_1)/100`.
In particular `ell=0` retains the exact identity term, with
`a_0=a_1`. Completeness of the spatial projections and the unique
division `k=ns+ell` give

\[
 \boxed{\quad L_{\rm op}^{-1}
 =\sum_{n=0}^{\infty}\sum_{\ell=0}^{s-1}
   \sum_{\boldsymbol a}A_{n,\ell,\boldsymbol a}.\quad}
 \tag{7}
\]

Use the full support and root

\[
 X_{n,\ell,\boldsymbol a}=\bigcup_{i=0}^{n+1}Z_{a_i},
 \qquad o_{n,\ell,\boldsymbol a}=o_{a_0}.
 \tag{8}
\]

Every entry of (6), `Q A Q^T`, and `A Q^T` is a cylindrical holomorphic
function of links with endpoints in (8). Endpoint Q factors read only
their own cells and add no support. All original fine source indices
and retained source centers carried by those matrices also lie in (8).
Adjacent centers are at distance at most `2Ls`; their B-balls intersect.
Consequently

\[
 \operatorname{coverNumber}(B,X)\le n+2,\qquad
 \max_{x\in X}\operatorname{sep}(x,o_{a_0})\le2Ls(n+2).
 \tag{9}
\]

For a fixed `a_0` there are at most `81^(n+1)` nonzero words. On (3),

\[
 \|A_{n,\ell,\boldsymbol a}(z)\|
 \le\frac\gamma{100}\rho^{ns+\ell}.
 \tag{10}
\]

Thus each coefficient has literal `LocalOn X`; it has `UsesFinal t X`
because its value already agrees whenever the links agree on X, without
needing any flag equality. This statement concerns the unmasked germ.
If it is multiplied by `1_(Healthy t X)`, the payload has the source's
UsesFinal behavior and its physical reads enlarge to `inspected X`.
No derivative of that hard indicator is taken.

Gauge changes cancel between adjacent matrix factors; each open matrix
has the original endpoint covariance. With its original field and source
actions, the full joint polynomial below is gauge invariant. Individual
tensor entries are generally gauge covariant, not gauge-invariant scalar
tests. This does not bypass that clause of October `Regular` or an invoice
whose statement is only for scalar invariant functions.

## 4. The whole Gaussian source exponent is localized

First take one original source generator per fine coordinate, `F=I`.
This is the complete original linear source polynomial; all fermionic
insertions are its coefficients. The physical Gaussian identity is

\[
\begin{aligned}
 &\int d_{C_f}\lambda\,K
       e^{-\lambda^TC_fD_W\lambda/2+\eta^T\lambda}\\
 &=L^{-6V_c}\frac{\operatorname{Pf}(C_fL_{\rm op})}
                         {\operatorname{Pf}(C_f)}
   \exp\Big[-\tfrac L2\chi^TC_c\chi
     +\tfrac L2\chi^TC_cQL_{\rm op}^{-1}Q^T\chi\\
 &\hspace{42mm}
     +\sqrt L\,\eta^TL_{\rm op}^{-1}Q^T\chi
     -\tfrac12\eta^TL_{\rm op}^{-1}C_f^{-1}\eta\Big].
\end{aligned}
 \tag{11}
\]

The factor in front remains in the gauge-body density. Dividing only this
Gaussian identity by its value at `chi=eta=0` defines its normalized
source polynomial; it has body one. The operator `D_W` itself need not
be invertible. No physical source-free Pfaffian is divided out.

For each actual open word, keep the complete even polynomial

\[
 E_{n,\ell,\boldsymbol a}
 =\tfrac L2\chi^TC_cQ A_{n,\ell,\boldsymbol a}Q^T\chi
  +\sqrt L\,\eta^TA_{n,\ell,\boldsymbol a}Q^T\chi
  -\tfrac12\eta^TA_{n,\ell,\boldsymbol a}C_f^{-1}\eta.
 \tag{12}
\]

Equations (7), (11), (12) are an exact activity identity for the whole
Gaussian exponent. Nilpotent exponentiation retains every source degree,
including coincident and saturated coefficients. The local term
`-L chi^T C_c chi/2` is kept explicitly.

Use W5's complete coefficient norm with retained radius `h` and the
actual source radii, bounded by a fixed `sup_a rho_a`. There are at most
`d_B^2` matrix entries in any endpoint pair. Every entry is bounded by
the matrix norm, and C is unitary. Equations (4), (10) give

\[
 |E_{n,\ell,\boldsymbol a}(z)|_{h,(\rho_a)}
 \le \frac{\gamma d_B^2}{100}\rho^{ns+\ell}
 \left(2Lh^2+2\sqrt L\,h\sup_a\rho_a
                   +\frac12(\sup_a\rho_a)^2\right).
 \tag{13}
\]

Canonical antisymmetrization can only reduce this coefficient triangle
bound. Its count includes all twelve components per site, both endpoint
blocks, and every original source tag. The bound assumes the displayed
supremum of source radii is finite independently of the period.

An arbitrary original source-row matrix F is obtained by its complete
linear substitution in eta; its actual coefficient norm and support
must be paid. For nonlinear original insertions and the untouched
commuting source family J, use the full identity in the companion (7):

\[
 \left\langle e^{-W\left(U,\lambda'
       +\sqrt L\,L_{\rm op}^{-1}Q^T\chi
       -L_{\rm op}^{-1}C_f^{-1}F^T\eta;\eta,J\right)}
 \right\rangle_{L_{\rm op}}.
 \tag{14}
\]

No interaction or source coefficient is removed in (14). Replacing every
inverse by (7) makes the support of each translated term the union of
its actual incoming support and all chosen open-word supports. A bound
on that incoming complete family remains necessary; it is not supplied
by the Gaussian calculation alone.

## 5. Literal ordered gauge derivatives and October rooted prices

In the inherited SU(2) color normalization `-tr(XY)/2`,
`||ad A||_op=2||A||`; see [Colors.lean][colors]. For k ordered directions
at the root of (8), the `dirBound` hypothesis is

\[
 \|A_{i,e}\|\le t(1+\operatorname{sep}(e.1,o))^q,
 \qquad 0<t\le1.
 \tag{15}
\]

By locality, directions outside edges read by X can be set to zero.
Use in (2) the individual radii
`s_0/[2k t(1+2Ls(n+2))^q]`. Their sum satisfies (3). Cauchy's formula
then bounds the coefficient sum of the k-th ordered derivative of
(12) by its right side in (13), multiplied by

\[
 \left(\frac{2kt}{s_0}\right)^k
       (1+2Ls(n+2))^{qk}.
 \tag{16}
\]

At k=0 this factor is one. The coefficient sum is taken outside the
supremum as in W5 equation (4); the bound on each entry in (13) is uniform
on the same polydisc, so this order of operations is respected.
Every finite word has a global real-analytic cylindrical representative,
including at the closed Healthy boundary.

The complete ordered-jet norm of (12) is bounded by (13) times

\[
 \left[\sum_{k=0}^{r}\frac{(2k/s_0)^k}{k!}\right]
 (1+2Ls(n+2))^{qr}.
 \tag{17}
\]

The scalar with k=0 inside the brackets is defined to be one. The factors
`1/k!` are exactly W5's jet norm; no derivatives are symmetrized.

Use the inherited convergence parameter

\[
 a_B=81e^\kappa\rho^s.
 \tag{18}
\]

If `a_B<1`, the complete far family `n>=1` obeys the following rooted
bound, with no volume factor:

\[
\begin{aligned}
 &\sup_{a_0}\sum_{n\ge1,\,0\le\ell<s,\,\boldsymbol a:a_0\ {
 fixed}}
 e^{\kappa\operatorname{coverNumber}(B,X)}
 |E_{n,\ell,\boldsymbol a}|_{o,X;h,(\rho_a)}\\
 &\le\frac{81\gamma d_B^2s}{100}e^{2\kappa}
 \left(2Lh^2+2\sqrt L\,h\sup_a\rho_a
                   +\frac12(\sup_a\rho_a)^2\right)
 \left[\sum_{k=0}^{r}\frac{(2k/s_0)^k}{k!}\right]\\
 &\hspace{9mm}\cdot
 (2Ls+1)^{qr}3^{qr}(qr)!
 \frac{a_B}{(1-a_B)^{qr+1}}.
\end{aligned}
 \tag{19}
\]

Indeed the word count is `81^(n+1)`, the cover cost is at most
`exp(kappa(n+2))`, and the residue sum is at most s. The remaining
positive scalar sum satisfies, term by term,

\[
 (n+2)^{qr}\le3^{qr}n^{qr},\qquad
 \sum_{n\ge1}n^{qr}a_B^n
 \le(qr)!\frac{a_B}{(1-a_B)^{qr+1}}.
 \tag{20}
\]

The last inequality follows from the rising-factorial binomial series.
The near family `n=0` is finite, genuinely local, and is bounded by

\[
\begin{aligned}
 &\frac{81\gamma d_B^2s}{100}e^{2\kappa}
 \left(2Lh^2+2\sqrt L\,h\sup_a\rho_a
                   +\frac12(\sup_a\rho_a)^2\right)
 \left[\sum_{k=0}^{r}\frac{(2k/s_0)^k}{k!}\right]
 (1+4Ls)^{qr}.
\end{aligned}
 \tag{21}
\]

A finite price in (21) is not a small irrelevant-interaction estimate.
Its full operator still has to be matched to the actual chosen reference
and its extracted couplings. The free bridge's complete Dirac contraction
is retained as an existing result, not used as a theorem about these
curved gauge coefficients.

Normal convergence in (19) also pays the finitely many gauge derivatives.
On every finite torus the matrix series has a common holomorphic germ;
the summable uniform majorants (16)--(20) identify its derivatives with
the ordered derivative series. This supplies the common-germ requirement
rather than only a bound on a closed Healthy set.

## 6. The actual parameter condition is retained

The explicit sufficient convergence condition is

\[
 \frac{\gamma^2s}{400}>\kappa+\log81.
 \tag{22}
\]

For `a_B<=1/2`, (19) remains valid with
`a_B/(1-a_B)^(qr+1)<=2^(qr+1)*81*exp(kappa-gamma^2 s/400)`.
Requiring that displayed right side of (19) to be at most a prescribed
share of an October allowance is an explicit additional inequality.
No already spent support slack is reused.

For fixed L, q, r, kappa, and source radii, the source choice
`B=ceil((log hat beta)^2)` makes the prefactor in (19) polynomial in B,
whereas the last displayed exponential is quadratic in `log hat beta`.
It can then pay the existing share `hat g^(11/5)=exp(-11 log(hat beta)/10)`
for sufficiently large `hat beta`, with L and the other constants fixed.
This is a conditional late-entry implication, not a proof that the
actual October ratio is fixed while beta grows.

If L varies, (1), (5), (22) retain their full dependence:

\[
 \frac{\gamma^2s}{400}
 =\frac{s}{100L^6(L^2-1)^2}.
 \tag{23}
\]

The actual calendar must therefore verify (19), (22), the period/patch
size inequalities, and their permitted selection order at its actual
L and B. Neither increasing the period nor positivity of the body makes
(22) true. This packet does not assert those full calendar hypotheses.

## 7. Supported variation of the actual Schur operator

For any real ordered first direction A, differentiation of the actual
matrix identity gives

\[
\begin{aligned}
 \delta L_{\rm op}&=\delta D_W+(\delta Q)^TQ+Q^T\delta Q,\\
 \delta L_{\rm op}^{-1}
 &=-L_{\rm op}^{-1}(\delta L_{\rm op})L_{\rm op}^{-1},\\
 \delta\{L(1-QL_{\rm op}^{-1}Q^T)\}
 &=-L(\delta Q)L_{\rm op}^{-1}Q^T
   -LQL_{\rm op}^{-1}(\delta Q)^T\\
 &\quad+LQL_{\rm op}^{-1}(\delta L_{\rm op})L_{\rm op}^{-1}Q^T.
\end{aligned}
 \tag{24}
\]

The complete mixed and source-contact derivatives in (11) are

\[
 \sqrt L\,\eta^T\left[-L_{\rm op}^{-1}(\delta L_{\rm op})
 L_{\rm op}^{-1}Q^T+L_{\rm op}^{-1}(\delta Q)^T\right]\chi,
\]
\[
 \frac12\eta^TL_{\rm op}^{-1}(\delta L_{\rm op})
 L_{\rm op}^{-1}C_f^{-1}\eta.
 \tag{25}
\]

The body response is `delta log Pf(C_f L_op)=Tr(L_op^(-1) delta L_op)/2`;
its normalized conditional-law contribution is kept in the companion
measure calculation. It is not omitted from a gauge derivative.

If the direction vanishes off a finite edge set, let E contain the whole
parent cells of its endpoints. Then `delta L_op=1_E delta L_op 1_E` and
the derivative of Q reads only E. With `a=max_e||A_e||`, the exact path
length and the eight Wilson hops give

\[
 \|\delta Q\|\le4(L-1)a,\qquad
 \|\delta D_W\|\le16a,\qquad
 \|\delta L_{\rm op}\|\le8(L+1)a.
 \tag{26}
\]

These derivative bounds are in the inherited physical color norm.
The previous bare Combes--Thomas argument holds at this ratio with
`alpha=log(1+gamma/16)` and cell distance. It yields, for retained sets A,B,

\[
\begin{aligned}
 &\|1_A\delta\{L(1-QL_{\rm op}^{-1}Q^T)\}1_B\|\\
 &\le La\left(\frac{16(L-1)}\gamma+
                    \frac{32(L+1)}{\gamma^2}\right)
 \exp[-\alpha(\operatorname{dist}(A,E)+\operatorname{dist}(B,E))].
\end{aligned}
 \tag{27}
\]

In the two terms containing `delta Q`, its near endpoint must meet E;
the other endpoint pays `2 exp(-alpha dist)/gamma`. The third term pays
both resolvents and (26). This proves (27), including the Q dependence.
Equation (27) alone is a decay estimate for a response; the finite
supports required by UsesFinal are supplied separately by (6)--(12).

## 8. A volume-independent payment for the complete source shift

The same inverse decay bounds every individual matrix entry. For any
fixed fine coordinate, there are twelve retained coordinates per cell
and `12 L^4` original fine source coordinates per cell. Counting all
of them gives the following complete coefficient norm for its translated
linear field:

\[
 \left|\sqrt L\,L_{\rm op}^{-1}Q^T\chi
       -L_{\rm op}^{-1}C_f^{-1}\eta\right|_{h,(\rho_a)}
 \le\frac{24}\gamma
 \left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4
 \left(\sqrt L\,h+L^4\sup_a\rho_a\right).
 \tag{28}
\]

The norm in (28) is for one specified translated component; it is
uniform in that component and in the volume. The four-dimensional
geometric factor bounds the torus sum by the sum over all integer lifts.
The seam signs have absolute value one. The original C matrix is a
signed permutation in the stipulated spin basis, so multiplication by
`C_f^(-1)` does not create further coefficient multiplicities.

If the original incoming field radius is at least the internal
`lambda'` radius plus the right side of (28), coefficientwise
submultiplicativity proves that the complete substitution (14) has
norm at most the original complete coefficient norm of W. This is an
explicit source-radius admission test, not a declaration that the actual
prescribed radii satisfy it. Arbitrary external source tags already in W
are carried unchanged; infinite commuting-source families still require
their original absolutely summable coefficient norm.

For literal gauge support prices, apply the open-word version of this
linear bound: replace the factor `d_B^2` in (13), (19)--(21) by `d_B`
and replace their quadratic source bracket by
`2 sqrt(L) h+sup_a rho_a`. Each chosen leg then carries its own full
word support. Multiplying legs uses W5's existing support-union and
ordered-jet product rules. No bare endpoint decay is substituted for
these gauge supports.

## 9. What is established and what remains

This proves an exact, gauge-local, normally differentiable decomposition
of the actual bare covariance, actual first physical Schur operator,
complete Gaussian source exponent and every translated source leg.
The compact gauge domain, full twelve coordinates, physical dilation,
body prefactor and original contacts are fixed throughout. The far
family has the explicit October rooted price (19); the near family has
the finite price (21).

The next missing application is still W5's equation (41) for the actual
`nu_V`. One must pay the density/denominator responses, correlated warning
events, near-operator/reference matching, the incoming interacting family,
actual source-radius admission, and every later effective gap/domain.
No covariance decay or preconditional locality theorem proves these
conditional-measure invoices. The full C15/C17 acceptance remains open.

[closed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md
[masks]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean
[path]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Path.lean
[support]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean
[colors]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean
