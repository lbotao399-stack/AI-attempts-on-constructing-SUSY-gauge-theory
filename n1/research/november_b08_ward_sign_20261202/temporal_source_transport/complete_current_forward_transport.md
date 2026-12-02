# Complete-current temporal transport in the original normalization

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, `/root/temporal_actual_test`. Task `cliff40-16`, Issue 150. Inputs are
the immutable source files listed below and PR 292 at
`7afea40e945d02113c0045ad58025cbc67d4ed1d`.

The complete original current obeys a one-sided temporal transport bound
with constant one in its original propagated norm. The statement keeps
both thermal arcs, all four spinor outputs and the complete electric
source. It concerns changing the clock of one complete source relative
to the other source. Translating the entire two-source configuration is
a different operation and leaves their separation unchanged.

## 1. Exact original-source adjunction

Use the original canonically normalized positive physical transfer `T`
and the complete two-step source `T_(Phi_a)`. Canonical scalar factors
accompany every transfer step and every marked kernel. The factorization
using `F_m^can` in [plane] absorbs the hopping-density normalization
appearing explicitly in [strip], equation (10); these conventions must
not be mixed or applied to only one side of a marked kernel.
The original spinor output `a` is retained and summed over all four
values when taking a squared norm. Here `Phi=v_1 chi^E+v_2 chi^B`, with
real coefficients `v_1,v_2`. This includes `chi=chi^E+chi^B` and each
complete electric and magnetic source separately.

The source map is the exact graded Berezin map [source], equations
(4), (8), (9), and (22). In canonical normalization its two elementary
orders are `c F_m^can` and `F_m^can c^dagger`. They are adjoints in the
original Majorana row convention. In particular,

\[
\left(F_m^{\rm can}[\lambda_a]\right)^\dagger
=\sum_b(-C\gamma_0)_{ab}F_m^{\rm can}[\lambda_b].
\tag{1}
\]

The complete electric middle coefficient is [plane], equation (5),

\[
\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}.
\tag{2}
\]

Its derivative acts on the entire coefficient. On the smooth original
Haar core, `D_i^j` is skew adjoint. For the exact coefficient in (2),

\[
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}^{\dagger}
=-\{D_i^j,v(F_m^{\rm can}[\lambda_b^j(x)])^{\dagger}\}.
\tag{3}
\]

This identity retains the derivative of `v`, the derivative of the full
canonical density, and the original coherent order. For example, writing
an anticommutator as its multiplication coefficient plus its derivative
coefficient gives `D(vF[lambda])+2vF[lambda]D`; the adjoint derivative of
the second coefficient is exactly what produces (3). Its higher Fock
terms cannot be removed before this calculation.

In the original coherent convention the fixed matrix `-C gamma_0`
is real and unitary. Direct four-spinor multiplication gives, for every
original spatial direction and every magnetic plane,

\[
\begin{aligned}
-\overline{\gamma_0\gamma_i}(-C\gamma_0)
&=(-C\gamma_0)(\gamma_0\gamma_i),\\
\overline{\gamma_i\gamma_j}(-C\gamma_0)
&=(-C\gamma_0)(\gamma_i\gamma_j).
\end{aligned}
\tag{4}
\]

The first sign is the Haar sign in (3). The real magnetic clover
coefficients and (1) give the second source adjunction. The complete
outer factors are `M_g K` and `K M_g`, which are mutual adjoints.
Consequently the entire two-step operator satisfies

\[
\boxed{T_{\Phi_a}^{\dagger}
=\sum_b(-C\gamma_0)_{ab}T_{\Phi_b}.}
\tag{5}
\]

Equation (5) is already established separately for the original electric
and magnetic sources in [plane], Section 2. Equations (1)--(4) verify its
coherent ordering and its complete electric derivative here. All density
derivatives, all Fock occupations, both incident electric bonds and all
four clover leaves stay inside (5). Coincident field products must first
be mapped by the complete source map; multiplying their separate mapped
operators is not valid. The distinct point-split cubic action variation
in [ward], equation (19), is not identified with the current in (5).

For complex `v_1,v_2`, the adjoint instead conjugates the coefficient
pair. No assertion that a general complex source has its own adjunction
(5), or that its electric-magnetic Gram matrix is real, is made here.

## 2. Complete one-sided transport with constant one

At the prescribed parameters

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3,
\tag{6}
\]

the original positive current normalization [current] is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.
\tag{7}
\]

Here the subscript `2` denotes the Hilbert--Schmidt norm on the entire
original physical Hilbert space. For every real `k` with
`0<=k<=N/6`,

\[
\boxed{
\sum_a\left\|
T^{(t-2)/2+k}T_{\chi_a}T^{(N-t-2)/2-k}\right\|_2^2
\le N^3Z_Nc_2(t).}
\tag{8}
\]

The same inequality holds for every real source in (5), with its own
original norm on the right. The constant is exactly one: equality holds
at `k=0` and at `k=N/6`. In particular, (8) includes the inward shift

\[
k=\frac{t-2}{2}=\frac N6-1.
\tag{9}
\]

This positive shift increases the short exponent from `(t-2)/2` to
`t-2`; it does not bring the source to the existing short-side cut.
Reaching that cut instead requires `k=-(t-2)/2`, which lies outside (8).

For an integer `k`, the complete source conjugation is formally
`T^k T_(chi_a) T^(-k)`. The weighted operator in (8) defines its required
closed Hilbert--Schmidt extension; no bounded inverse-transfer estimate
is asserted. Indeed both powers in (8) are at least `(t-2)/2>0` over
the entire stated interval. The source itself is Hilbert--Schmidt by
[plane], equation (2). On the dense range where the formal conjugation
is defined, its weighted product equals the operator displayed in (8).
Closure gives exactly that displayed extension.

To prove (8), first take the adjoint of each entire column in (7).
Equation (5) and unitarity of its complete four-row matrix interchange
the two thermal exponents without changing their summed squared norm.
Thus the left side of (8) has the same value at `k=0` and `k=N/6`.
Its full positive transfer spectral expansion is log convex in `k`:
every summand is a nonnegative squared source matrix element times the
exponential of an affine function of `k`, and Hölder's inequality
applies to the entire summable expansion. Log convexity between these
equal endpoints proves (8). This argument retains every physical
transfer state and both orientations of every spectral pair.

Equivalently, every interchanged spectral pair carries a positive
multiple of

\[
\cosh\!\left[
\frac{N-2t-4k}{2}\log\frac{\lambda_r}{\lambda_s}\right],
\tag{10}
\]

where `lambda_r,lambda_s>0` are original transfer eigenvalues. The
absolute value of the coefficient of their logarithmic ratio is no
larger than at `k=0` precisely on the asserted interval. The full
source adjunction is essential for this pairing. It need not hold for
one isolated differentiated-density constituent.

## 3. The mixed original and transported complete columns

For integer clocks the mixed form below is the actual original
correlation. For other real clocks it denotes only the positive
functional-calculus continuation of that same trace formula. With one
unchanged full current and one transported full current, it has the
exact original normalization

\[
\begin{aligned}
&\sum_a\operatorname{Tr}\left[
\left(T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right)^\dagger
T^{(t-2)/2+k}T_{\chi_a}T^{(N-t-2)/2-k}
\right]\\
&\qquad=N^3Z_Nc_2(t+k).
\end{aligned}
\tag{11}
\]

The equality follows by combining the two left transfer powers and
cyclically combining the two right powers, with all source factors in
their original order. Equations (7)--(8), or the same complete positive
spectral sum at transport `k/2`, imply

\[
\boxed{0\le N^3Z_Nc_2(t+k)\le N^3Z_Nc_2(t),
\qquad0\le k\le N/6.}
\tag{12}
\]

An insertion of an independently controlled positive spatial form at
this same propagated cut can be paired with (8) by the ordinary
Cauchy--Schwarz inequality for that form. The form bound must hold on
the transported complete column as well as on the original column.
Equation (8) alone does not establish a new bound for such an insertion.

## 4. Exact placement and acceptance boundary

The consequence (8) applies to transporting the whole original source
inward. It extends the inherited symmetry and log convexity of the
positive current reading to an explicit closed transport statement at
the prescribed coupling. It introduces no new current-moment supplier.

Moving a multiplier from inside a fixed-separation original thermal word
to a different cut generally creates the two opposite shifts `k` and
`-k`. Equation (8) controls the first shift in its stated orientation;
it does not control the second. Nor can a transported sign at the clock
`t+2k` be substituted for the original Ward sign at `t=N/3`. Translating
both complete sources together preserves their separation, whereas
(8) changes the separation of the complete two-source positive norm.

Likewise, a changed source satisfying a unitary adjunction contracts in
its own norm. Its initial comparison with the original `chi` still has
to be proved. In particular, no comparison of the complete
`chi^B-chi^E` norm with the complete `chi^B+chi^E` norm, and no bound on
the separate point-split Ward action-variation source relative to that
original norm, follows from (8).

The independent complete temporal padding calculation proves a sharper
bound for the inward-transported full centered time derivative. That
calculation keeps its cross term and the exact span-four coherent mark.
It must be used with its actual transported clock. The full interacting
condition `P_N(-1/2,4 log N)<0` at the prescribed original separation
remains unproved. No score file is changed by this note.

## Sources and verification

The analytic proof uses the complete original operator statements,
without a finite physical-state or representation cutoff. The companion
exact checker verifies the original four-spinor Clifford identities,
complete coherent adjunction, both coefficients of the electric Haar
anticommutator, and ordered cubic adjunction on all sixty-four states
of a six-mode canonical algebra with nonreal pairing and a noncommuting
number-matrix tangent. These are algebra checks, not an evaluation of
the interacting gauge integral. All coincident coefficients are formed
using the full ordered source map.

`verify_full_current_adjunction.py` passed 658 exact checks, including
all 220 independent cubic coherent coefficients and all 220 of their
complete density derivatives. Its execution receipt records the exact
executed checker hash and the arithmetic version. The analytic
transport statement follows from the full original adjunction and log
convexity; it is not extrapolated from the finite CAR calculation.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[strip]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_defect/strictness/full_ward_defect_adjoint.md

The exact source manifest `complete_current_transport_source_manifest.json`
records all five original paths, immutable commits, Git blobs, byte
lengths and SHA-256 hashes. Every cached source was rehashed against its
pinned Git blob. The current-moment source has blob
`d2f5ae701d9a543cf0525137374889a0ba318a21`; the complete Ward strip source
has blob `fe4608211f6a5f446ec334451e326bb1cb7d63e3`. Distinct internal
mathematical review is required before acceptance.
