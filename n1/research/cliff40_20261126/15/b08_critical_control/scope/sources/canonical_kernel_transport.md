# Direct transport for the canonical 81-path kernel

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_coarse_integral`.
Issue149 / `cliff40-15`, original Wilson B08. Main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`; parent packet:
`ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.

This is a direct theorem for the **canonical normalized 81-path
kernel**, the same gauge law used by the companion physical-current
domain theorem. It does not identify that kernel with the October
all-tag prediction/noise law. Its proof needs no curvature restriction
on the real compact input or output gauge fields.

## 1. Actual kernel and the changed-link count

Retain the exact kernel in
[the original coarse-response theorem](sources/original_variable_coarse_response.md)
and [the actual-law proof](sources/actual_law.md):

\[
 K_\beta(\bar U\mid U)
 =\prod_e
 \frac{\exp[\beta\operatorname{Tr}(\bar U_e^{-1}M_e(U))/2]}
 {\displaystyle\int_{SU(2)}
       \exp[\beta\operatorname{Tr}(V^{-1}M_e(U))/2]dH(V)}.
                                                               \tag{1}
\]

Every one of the eighty-one original transports in `M_e` remains.
Their convex average has operator norm at most one. Thus the real
trace observable `Y_e=Tr(bar U_e^(-1) M_e(U))/2` belongs to `[-1,1]`.
The denominator depends on the actual fine field and is retained.

Each averaging support has at most 162 fine vertices, in its two
adjacent side-three cells. A fine vertex belongs to at most eight
such original supports: the corresponding coarse cell has four
outgoing and four incoming bonds. This is also the literal incidence
count in the cited actual-law proof, Section6, and coarse-response
proof, Section2.

Suppose two real compact fine fields differ on `s` positive fine
links. Include both endpoints of every changed link. Let `E` be all
coarse bonds whose original averaging support meets one of those
endpoints. Any factor (1) that can change belongs to this set, and

\[
                    \boxed{|E|\le16s.}                  \tag{2}
\]

This conservative count permits overlaps and repeated seam reads.
Periodic identifications only reduce the cardinality. It does not
replace any actual averaging path or coarse bond.

## 2. Complete downstream coefficient comparison

Let `F(bar U)` be any bounded measurable function into the complete
coefficient norm of all retained and original sources, with their
prescribed radii. More generally it can take values in any Banach
space. Define `osc_e F` as the supremum norm of its difference when
only coarse link `e` changes. For distinct links `b,e`, `osc_{b,e} F`
is the corresponding four-term alternating-difference supremum.
Let `T_beta F(U)` denote the exact integral of (1) against `F`.

For every bond outside `E`, draw the two outputs identically from
their common normalized factor (1). For a bond in `E`, draw the two
outputs independently, each from its own actual normalized factor.
This is a coupling of the full product kernels. Its paired outputs
agree outside `E`, so a telescoping over the links in `E` gives

\[
 \boxed{\|T_\beta F(U)-T_\beta F(\widetilde U)\|
                    \le\sum_{e\in E}\operatorname{osc}_e F.}
                                                               \tag{3}
\]

The entire source coefficient norm is used in (3), not a selected
source degree. No kernel-density ratio appears.
For a strictly positive bounded scalar `w`, the same coupling yields

\[
 \frac{T_\beta w(U)}{T_\beta w(\widetilde U)}
 \le\exp\!\left(\sum_{e\in E}\operatorname{osc}_e\log w\right)
 \le\exp\!\left(16s\sup_e\operatorname{osc}_e\log w\right).
                                                               \tag{4}
\]

The hypothesis in (4) is a verified logarithmic oscillation bound
for a positive downstream weight. No such bound is inferred for a
signed generated source density.

If repairing the fine input also changes its downstream source
function, retain the exact decomposition

\[
\begin{aligned}
 T_\beta F_U(U)-T_\beta F_{\widetilde U}(\widetilde U)
 ={}&T_\beta(F_U-F_{\widetilde U})(U)\\
 &+T_\beta F_{\widetilde U}(U)
             -T_\beta F_{\widetilde U}(\widetilde U).
\end{aligned}                                               \tag{5}
\]

The first term retains the full changing fermion polynomial, source
rows, contacts and scalar factors. It needs its own actual norm
estimate. Equation (3) bounds only the last two terms. This same
decomposition precedes every differentiated use below.

## 3. Bare-coupling and mass responses

Hold the original fine fields fixed and differentiate the original
bare coupling `beta=4/g^2`. One factor of (1), denoted here by its
probability measure `nu_beta,M`, has the exact normalized score

\[
 \partial_\beta d\nu_{\beta,M}
          =[Y-\mathbb E_{\nu_{\beta,M}}Y]\,d\nu_{\beta,M}.
                                                               \tag{6}
\]

The mean subtraction differentiates the actual fine-dependent
denominator. For a scalar of range length at most two, the two-copy
covariance identity gives

\[
 \|\operatorname{Cov}(Y,f)\|
 \le\tfrac12\operatorname{osc}(f).
                                                               \tag{7}
\]

Indeed `Cov(Y,f)=E[(Y-Y')(f-f')]/2`, and
`E|Y-Y'|<=1`; the latter follows by integrating
`2 P(Y<=t)[1-P(Y<=t)]` over an interval of length two.
Condition on every other output link and sum all normalized scores:

\[
 \boxed{\|\partial_\beta T_\beta F-T_\beta\partial_\beta F\|
                  \le\frac12\sum_e\operatorname{osc}_eF.}
                                                               \tag{8}
\]

In the coupling for (3), an affected bond has two **independent**
output variables and two normalized scores, each with its own `M`.
Varying the first affects only the first source function; varying
the second affects only the second. Each therefore costs
`osc_e F/2`. On an unaffected bond there is one common output,
and its difference costs `sum_{e in E} osc_{b,e} F/2`.
This proves the exact marked comparison

\[
\begin{aligned}
 &\|\partial_\beta[T_\beta F(U)-T_\beta F(\widetilde U)]\|\\
 &\quad\le\sum_{e\in E}\operatorname{osc}_e\partial_\beta F
       +\sum_{e\in E}\operatorname{osc}_eF
       +\frac12\sum_{b\notin E}\sum_{e\in E}
                                    \operatorname{osc}_{b,e}F.
                                                               \tag{9}
\end{aligned}
\]

In particular there is no exponential in `beta` in (3), (8), or
(9). The first response is local if its actual mixed oscillation
sum is finite. That summability is not assumed to follow from a
small coarse Taylor disk alone.

All mass marks act on `F`, since (1) has no bare-mass dependence
at fixed original fine fields. Every higher beta mark also has an
explicit finite-volume bound. If there are `n` output bonds, the
coupling above has `n+|E|` independent variables, each with a trace
observable in `[-1,1]`. For a complex beta increment of modulus at
most `1/[4(n+|E|)]`, its normalized joint density has total variation
norm at most two: the numerator is at most `exp(1/4)<4/3`, and the
denominator modulus is at least `2-exp(1/4)>2/3`. Cauchy's formula
and Leibniz therefore give, for every `p,q>=0`,

\[
\begin{aligned}
 &\|\partial_m^p\partial_\beta^q
       [T_\beta F(U)-T_\beta F(\widetilde U)]\|\\
 &\le\sum_{e\in E}\operatorname{osc}_e
                         \partial_m^p\partial_\beta^qF\\
 &\quad+2\sum_{j=1}^{q}\binom qj j![4(n+|E|)]^j
       \sum_{e\in E}\operatorname{osc}_e
                         \partial_m^p\partial_\beta^{q-j}F.
                                                               \tag{10}
\end{aligned}
\]

For no output bonds the kernel is the identity. These are complete
normalized marks; the higher-order bound is explicitly extensive.
Changes of input fields, source functions or parameter coordinates
require their chain-rule terms in addition to (6).

## 4. Exact physical use and the remaining interface

With original fine fields fixed, integrating every auxiliary
Majorana field in its normalized Gaussian block leaves the original
fine insertion. As a function of auxiliary output gauge fields it
is constant. Thus the kernel-only transport and coupling marks above
are zero in that completely saturated original-field fibre. If the
fine input itself is repaired, the original fine insertion changes;
the first term of (5) retains that entire change. No fine-field bad
event has been bounded by the zero-oscillation observation.

The special October Bernoulli-mask conclusion does **not** transfer
to (1). Its one-link distribution depends on the actual matrix
`M_e(U)`, including its norm. Even after a polar Haar shift, its
radial concentration changes with that norm. A canonical mask
therefore need not have an input-independent probability. We prove
no mask-factorization statement for this canonical kernel.

This theorem can now be used on the same canonical law as the
companion physical-source domain result. That result gives a small
fixed-center coarse Taylor radius and connected source norms. It
does not yet give the global complete downstream oscillations in
(3), (9), or a positive envelope as in (4), on the entire coarse
compact domain. The coefficient's possible distant dependence on
its real coarse center also remains. No automatic iteration or
transfer to an October generated history is inferred.

The full physical current determinant still has its two independent
coarse integrations and requires a lower bound and a relative marked
comparison at its signal scale. The common physical partition
cancels from its Ward ratio. B08 stays open; Wilson score stays 40.

## 5. Verification

Run `python3 -I -B verify_canonical_kernel_transport.py --check`.
The small exact verifier checks the two-cell support-incidence bound
on complete finite periodic grids; complete normalized product-kernel
couplings with different input-dependent means; both affected scores,
the unchanged-link score and the complete twelve-source polynomial
oscillation inequalities; the input-dependent-function decomposition;
and an explicit failure of a universal radial mask probability for
different averaging norms. Its rational SU(2)-subgroup fixtures are
finite algebra checks, not approximations to a Haar integral or
evidence for an interacting physical trajectory. The continuous-Haar
and arbitrary-period claims are proved above. Separate internal AI
review, not self-review, is required for this component.
