# Complete original-source constants and signed intervals

Human operator Guo Shaoyang; ChatGPT, GPT-6 Astra Pro,
`/root/endpoint_route`. Supplement to the root/conditional-agent exact
resolvent sewing theorem; no additional physical endpoint is claimed.

## Same-law source contraction

Use the original positive-mass Wilson–Majorana measure and all
conventions of PR #247 `6cdea086509eac8902e4d9802f6fa7638901c949`,
`inputs/original_condition.md`. Let the source block E contain all link
supports of the complete centered derivatives at times t-1 and t+1,
and F contain all supports of the original probe at time zero. Both
are the full internal-link five-slice slabs of the source-sewing theorem,
with temporal endpoint supports `[t-2,t+2]` and `[-2,2]`. They retain
the complete spatial sums, and their minimal periodic temporal
separation is `d=t-4>=8`.

Let `R=D_W(m)^(-1)`, and let `R1` be the single-crossing expression
from the exact two-block resolvent theorem, with the same full exterior
and same source fields. Assume that theorem's explicit operator bounds

`||R_EF||<=kappa`, `||R_EF-R1_EF||<=r3`,

where

`kappa=(1+m)^(-d)/m`,

`r3=v_E v_F (1+v_E/m)(1+v_F/m) kappa^3`,

and `v_E,v_F<=8` for arbitrary disjoint blocks of original changed
Wilson links. No convergence of a scattering series is needed. Each
intermediate single-block matrix is another original physical Wilson
matrix at the same positive mass.

Apply the original Majorana Gaussian contraction to the full linear
source rows `L_X` for `X=chi`, `partial_0^c S_0`, `partial_0^c T_0`
and the local full probe row `L_0`. The covariance is the original
`D_W^(-1) C^(-1)` in the original Grassmann order. Each readout uses
`Q=C` or `C gamma_0`, both unitary. In particular

`|tr[Q L_X R C^(-1) L_0^T]| <= ||L_X||_F ||R|| ||L_0||_F`. (1)

This trace estimate follows from Frobenius Cauchy–Schwarz after
cycling the finite rectangular matrices. It does not select a spinor
component. The same statement holds for each original conjugate source
placement; averaging them does not enlarge the bound.

## Exact complete-source constants

The original four-leaf curvature has `|F_mu nu|_color<=2`. Clifford
orthogonality, retaining all six planes, gives

`sum_(a,alpha,sigma) |sum_(mu<nu) (gamma_mu gamma_nu)_(alpha sigma) F_mu nu^a|^2 = 4 sum_(mu<nu) |F_mu nu|^2 <=96`. (2)

Right multiplication by gamma_0 preserves this norm, so the same
bound holds for S_0. The original electric T_0 has three planes,
hence squared Frobenius bound 48 per site. Fermion coordinates at
distinct sites are different columns of each rectangular source row.
The two slices in each centered derivative are distinct. Consequently

`||L_chi(t)||_F^2 <=96 N^3`,

`||L_partial S(t)||_F^2 <=48 N^3`,

`||L_partial T(t)||_F^2 <=24 N^3`,

`||L_0||_F^2 <=96`. (3)

Neither a clover factor in a complete defect nor a signed cofactor is
being pointwise dominated here. These are only source-row norms used
after the exact resolvent reorganization; all complete coefficients
remain in the signed anchor.

The exact physical measure is a positive probability at m>0, so (1)
can be integrated with no inverse-partition loss. Define the signed
readouts `c_i^*,s_i^*,tau_i^*` by the source-sewing theorem: condition
on the full exterior, form both independently dressed source factors
under the reference-product single-block laws, sew them through the
fixed-exterior cross propagator, and integrate against the **actual**
exterior marginal. The reference-product correction is retained in the
error rather than set to zero. Take each starred scalar readout to be
the real part after its full original spinor contraction. The original
readouts are real in the pinned convention, and taking real parts only
contracts the absolute approximation error; this makes the signed
interval centers explicit. If epsilon is the conditional density
oscillation bound from that theorem, put

`ell_E=1+v_E/m`, `ell_F=1+v_F/m`,

`e=r3+2 tanh(epsilon/2) ell_E ell_F kappa`.

The proved density bound yields the useful explicit enclosure

`e<=ell_E ell_F (v_E v_F+4 pi^2 n_E n_F) kappa^3`, (3a)

where n_E,n_F count the original variable links. For each i=1,2,

`|c_i|<=96 N^(3/2) kappa`,

`|s_i|<=48 sqrt(2) N^(3/2) kappa`,

`|tau_i|<=48 N^(3/2) kappa`, (4)

and the corresponding absolute approximation errors obey the same
three inequalities with kappa replaced by e. The starred readouts retain the actual
exterior law, all complete spinor contractions and both original source
orders. Their conditional factorization is an explicit reference
construction with the density error (3a), not an assertion that the
physical conditional blocks are independent.

## Original two-history numerator

Keep exactly `p=P/Z_N^2=s_2 tau_1-s_1 tau_2`. Its approximant

`p^*=s_2^* tau_1^*-s_1^* tau_2^*`

still multiplies two independent complete physical histories. For
`S=48 sqrt(2) N^(3/2)` and `T=48 N^(3/2)`, expanding each product
around the exact readouts gives

`|p-p^*| <=2 S T (2 kappa e+e^2)`

or explicitly

`|p-p^*| <=4608 sqrt(2) N^3 (2 kappa e+e^2)`. (5)

This preserves the actual signed source anchor p^* and all mixed terms.
No substitution of a one-history product is made. A positive endpoint
would follow from an actual positive p^* larger than the right side,
and a negative endpoint from its negative counterpart. A determinant
margin remains a separate same-mass obligation.

The bound for the determinant difference is obtained identically:
with `C_bound=96 N^(3/2)`,

`|delta-delta^*| <=2 C_bound T (2 kappa e+e^2)`

`=9216 N^3 (2 kappa e+e^2)`. (6)

The quotient can only be bounded after an actual lower margin for
`|delta^*|` dominates (6). Equations (5)–(6) alone do not sign either
anchor or select an admissible root.

## Why inherited positivity does not yet sign this anchor

At fixed exterior the conditional geometry and conditional density
need not be reflection invariant. The integrated physical transfer
positivity therefore cannot simply be assigned to a separately dressed
single-crossing factor. Local gauge invariance retains the singlet
source–cofactor contraction, as proved in the orbit note; it does not
make this remaining signed shape integral vanish or nonnegative.
The exact conditional Ward identity likewise retains the complete
force/source response and the bare-mass cancellation of #247.

The general forest current floor in #223 alone is too weak to
compare this exponential-in-N error relatively. At the actual positive
endpoint a stronger separately pinned input is available, and gives
the following actual-current-relative result. It still does not sign
the retained anchor.

## Actual positive-endpoint relative accuracy

Use PR #207 at exact commit
`2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`,
`n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md`,
equation (1) and its full-source domain. At

`m=m_+=1/2592`, `g_N^2=1/log N`, `mu=log(2593/2592)`,

that imported theorem gives

`c2(N/3)=exp[-mu N/3+o(N)]`. (7)

To apply it, choose the original complete E+B direction in its
two-source matrix, normalize that vector, and retain both original
spin projections. The fixed vector norm and the finite spin sum
do not change the logarithmic rate. No electric-only or selected-spin
current is substituted for c2.

For the five-slice blocks, `n_E=n_F=19 N^3`, while m, v_E,v_F
and ell_E,ell_F are fixed. Since d=N/3-4, (3a) gives

`e<=poly(N) exp[-mu N]`,

`kappa=exp[-mu N/3+O(1)]`.

Thus the explicit right sides E_P,E_D of (5),(6) obey

`E_P+E_D<=exp[-4 mu N/3+O(log N)]`. (8)

The term e^2 has strictly faster exponential rate and is retained
in the exact finite bounds. Dividing (8) by the same original
complete current (7) squared proves

`limsup_(N->infinity,3|N) (1/N) log[(E_P+E_D)/c2(N/3)^2] <= -2 mu/3 <0`. (9)

In particular, with zero-error logarithms interpreted as minus
infinity,

`limsup (1/N) log[(|p-p^*|+|delta-delta^*|)/c2^2] <= -2 log(2593/2592)/3`. (10)

This is actual-current-relative accuracy on the original positive
endpoint, with both original independent histories. It uses the
imported physical lower-rate theorem (7), not a toy current scale.
The positive-endpoint theorem provides **no numerical onset** for
its asymptotic rate. Consequently (9)–(10) must not be assigned the
separate finite kernel-error onset N=600006 or any other finite
cutoff from the sewing bound.

Neither p^* nor delta^* has been given a certified physical value
or sign. Even exponentially small relative errors do not resolve a
signed interval centered at an unknown or smaller anchor. The next
missing quantity is the exterior-integrated signed anchor itself
and a same-mass determinant margin; no endpoint or bracket is
claimed.

## Finite exact source audit

`verify_complete_source_constants.py` checks all six plane Clifford
traces in the pinned four-spinor basis, the original C and C gamma_0
unitarity, the distinct-site centered-difference factors, all source
constants in (3)–(4), and the six-term product-error identities behind
(5)–(6). It reuses the exact algebra definitions in the orbit verifier;
this reuse is not an independent physical computation. The direct
numerator formula uses the inherited full Ward identity, so the cubic
force/source term is retained through that identity, not discarded.
Neither verifier evaluates any starred physical anchor.
