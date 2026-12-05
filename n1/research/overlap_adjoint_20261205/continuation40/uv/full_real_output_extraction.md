# Complete real-jet extraction from the actual compact overlap output

Author: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Route: `adjoint_overlap`. Input pins and the source-complete integration
domain are those of [real_compact_input_stability.md](real_compact_input_stability.md).
This note proposes a C13 closure at the actual first-step scope; it does
not modify a criterion or a ledger and requires a distinct review of the
complete integration supplier chain.

The new result is a complete finite-cutoff matching prescription using
real coarse jets, including the entire scalar normalization and every
higher fermion/source degree. The smooth physical collar need not be
holomorphic. No interacting critical-mass or next-step reentry result
is asserted.

## 1. The full output, including every reference factor

Use the original `D_m`, `C_f`, `C_c`, `L`, `G`, `A_c`, `M`, `H`, `Q`,
`F`, `chi`, and left tags `eta` of C04. The exact pre-gauge-integrated
polynomial is

\[
3^{-6V_c}\operatorname{Pf}(C_fL)
\exp\left[\frac12\chi^TA_c\chi+\eta^TFM\chi+
                         \frac12\eta^TFHF^T\eta\right].       \tag{1}
\]

It is multiplied by the actual `prod_p W_beta(U_p)` and integrated on
the exact hard fiber. Every variable in (1) remains, even where the
unlifted vacuum Pfaffian or a retained Pfaffian vanishes.

Let `v*` be the actual stationary free-link center, and use the exact
real-gas change `u=g T_J phi`, not an exact inverse square root in its
place. There are 240 independent free links and hence 720 real log
coordinates per coarse cell after the 80 forest gauges are integrated
with their normalized Haar volume one in the scalar reference.
For arbitrary noncovariant source rows their transformed orbit
dependence remains in an additional normalized product-Haar integral,
as specified below; it is not set to one. Write `J(v_e)` for the density
of that same normalized Haar measure in the same real log coordinates:
`dH(U_e)=J(v_e) d^3 v_e`. This keeps whatever generator coordinates are
used in the pinned physical chart; it introduces no new normalization.
In particular `J` includes its normalized scalar constant.

With `p` the probability of the fixed good ball under one standard
three-dimensional Gaussian, the exact scalar factor before the gas is

\[
\begin{aligned}
&3^{-6V_c}e^{486\beta V_c}\,
 g^{720V_c}(2\pi)^{360V_c}\det T_J\,p^{240V_c}
 e^{-S_B(v*)/g^2}\\
&\qquad\times
 \prod_{e\ {\rm free}}J(v_e^*)
 \prod_{p\ {\rm fine}} w(P_p(v*))\,
                   \operatorname{Pf}(C_fL_{v*}).              \tag{2}
\end{aligned}
\]

There are 486 fine plaquettes per coarse cell, and exactly

\[
 e^{(\beta/2)\operatorname{Tr}P_p}
 =e^\beta e^{-E_p/g^2},\qquad
 E_p=2(2-\operatorname{Tr}P_p),\qquad g^2=4/\beta .          \tag{3}
\]

Equation (2) therefore retains the Wilson constant originally present
in the regulator. The factor `(2 pi)^(360 V_c)` converts Lebesgue
integration to the normalized standard Gaussian; `p^(240 V_c)` comes
from the exact three-coordinate good/bad splitting, one factor per
free link. It is not `p^(720 V_c)`. The determinant in (2) is
`det T_J`, and the whole residual `K_J` stays inside the gas.
There is no additional Hessian determinant. Every Haar factor is
present once, as its value in (2) times its actual ratio inside the gas.
Every collar factor is treated in exactly the same way.

Multiply (2) by the full C04 reference exponential (1) evaluated at
`v*`, and by the exact Grassmann-valued gas. Its logarithm is the
full physical effective logarithm. In particular its scalar part is
not the normalized conditional logarithm from which the scalar gas
constant has been removed. Put that constant back before extraction.

This reference placement applies directly to physical gauge-covariant
row words: their fine orbit dependence cancels in the exact change
of variables. For an arbitrary external row `F`, keep the full
transformed `F` and the 80 orbit Haar variables per cell inside the
source integral. Factor only the orbit-independent retained quadratic
out of that integral. The mixed and source-contact blocks, including
their values at `v*`, are then exact source atoms in the gas. Their
norms carry at least one original-source radius, so choosing those
fixed radii sufficiently small gives the primitive reserve without
discarding any of their coefficients. Their Haar measure is a product
probability measure, their support is the actual row/forest support,
and the same coefficient norm bounds their integration. The two
placements are exact versions of the same source polynomial; no
source-dependent reference is removed from an orbit integral as if
it were a scalar constant.

## 2. A complete real-jet budget for that logarithm

Use the suppliers' rooted connected-support norm, retained radius two,
and the positive radii of every original source. Radius two is a norm
parameter, not a rescaling of a field or an action. The real-gas proof
allows any fixed finite retained radius by making its finite long-tail
selection and `g_0` choice with that radius.

For a prescribed finite order `k`, use the exact real coarse Taylor
coefficients through order `k`, with their factorial denominators and
bookkeeping radius `rho>0`, as in the real-jet supplier. The complete
norm is submultiplicative in the truncated *mark* algebra. No physical
field, source or interaction is truncated. Its norm bounds any
coefficient of mark degree `n<=k` by `rho^(-n)` times the total norm,
by the definition of the finite jet sum; Cauchy's formula is not used.

Choose an exponent `4a>0` below all the proved support reserves.
The complete rooted budget `epsilon` is the sum of the following
actual terms, each taken in that same real-jet and full-source norm:

\[
\begin{aligned}
\epsilon={}&e^{4a}
 |-6\log3+486\beta+720\log g+360\log(2\pi)+240\log p|\\
&+\|\operatorname{Tr}\log T_J\|
 +g^{-2}\|S_B(v*)\|
 +\left\|\sum_e\log J(v_e^*)\right\|\
&+\left\|\sum_p\log w(P_p(v*))\right\|
 +\|\log\operatorname{Pf}(C_fL_{v*})\|\\
&+\left\|\frac12\chi^TA_{c,v*}\chi
       +\eta^TFM_{v*}\chi+\frac12\eta^TFH_{v*}F^T\eta\right\|
 +\|\log(\text{complete gas})\| .                           \tag{4}
\end{aligned}
\]

All norms on the right are *rooted* norms, so the scalar sums are not
bounded by an uncontrolled volume factor. The first term is already
per coarse cell. Equation (4) keeps the reference source cross and
contact terms in their actual reference position and includes only
the reference-subtracted interaction inside the last term.
For the arbitrary-row orbit version just described, their reference
contribution is zero outside the gas and their entire contribution
is in its last term. Equation (4) uses that same placement throughout,
so it neither omits nor counts a reference source term twice.

Here is why every term is a finite volume-independent supplier rather
than an assumed full-output bound. The stationary equation has a
uniform positive finite-range Hessian. Its real derivatives are the
explicit inverse-and-local-vertex tree convolutions in Sections 2--3
of `REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md`, with every coarse
mark and root anchored. Substitution into each finite Wilson/Haar/collar
word gives their displayed finite real-jet bounds. Reference plaquettes
are uniformly inside the true collar, so `w(P_p(v*))` has an actual
strictly positive uniform lower bound; logarithms here, unlike at a
rough integration point, are legitimate. The same is true for the
normalized Haar density on the strict principal reference chart.

`T_J` is a fixed finite polynomial of the positive Hessian, with a
uniform positive spectral window. Its log is represented by a
convergent trace series after a fixed scalar division; chunking finite
powers gives connected supports, and marking up to `k` factors gives
the same geometric sums with finite powers of word length. This is
the same finite-chunk proof used for `log Pf(C_f L)` in the pinned
network supplier, applied to this explicitly positive finite-range
matrix. The latter Pfaffian and all reference blocks in (1) are already
covered by that supplier. The complete gas is covered by the real-gas
proof and its finite real-jet extension, including (2) of the stability
note when an additional input is present. Thus (4) is a quantified
sum of proved finite rooted constants; its explicit `g^(-2)` and
`log g` prices have not been declared small.

The fixed finite operators used below also have finite real-jet norms.
The existing conservative bounds

\[
24e^a,\qquad216e^{3\rho+2a},\qquad1250e^{12\rho+17a}          \tag{5}
\]

for a mass, covariant first derivative and clover-pair representative
remain sufficient: their full finite-word analytic coefficient
majorants bound their finite real jets as well. They are algebraic
operator bounds, not a transfer of a Wilson physical measure.

## 3. Every allowed local tensor through engineering dimension four

The asymmetric hard forest is not assigned a coordinate symmetry
which its output does not possess. Keep the complete conservative
list invariant under its actual gauge symmetry and fermion parity:

* The vacuum density, one representative.
* `chi^T C Gamma chi/2`, summed over sites and all three adjoint colors,
  for `Gamma=1`, each of the four distinct triple products of the
  original four gamma matrices, and their ordered quadruple product:
  six representatives.
* `chi^T C Gamma nabla_mu^U chi/2`, for the four single gamma matrices
  and the six distinct ordered double products, for every one of the
  four derivative directions: forty representatives.
* `sum_x tr_2(F_p(x) F_q(x))`, for every unordered pair of the six
  coordinate planes, including coincident and complementary planes:
  twenty-one representatives.

There are exactly `1+6+40+21=68`. The derivative is the actual central
covariant nearest-neighbor difference with its AP seam. The curvature
is the actual packet's clover

\[
 F_{\mu\nu}(x)=\frac18\sum_{\text{four positive clover leaves}}
                                      (U_p-U_p^{-1}).          \tag{6}
\]

With the literal overlap donor charge matrix
`C=spinJ^(-1) chir`, the exact transpose rule is

\[
 (\gamma_{\mu_1}\cdots\gamma_{\mu_n})^T C
 =(-1)^{n(n+1)/2}C\gamma_{\mu_1}\cdots\gamma_{\mu_n}.        \tag{7}
\]

Since `C^T=-C`, `C Gamma` is skew at degrees 0,3,4 and symmetric at
degrees 1,2. Grassmann skewness and central-difference integration by
parts therefore give exactly the six and ten spinor classes above.
All sixteen spinor matrices have squared full spin-color trace twelve.
No Weyl projection, color-frame selection or local axial order-four
symmetry is used. In particular the scalar mass is retained.

For completeness, the scalar engineering classification is of the
*summed* functional. Degree one is a vanishing color trace. Gauge
variation of a degree-two `tr A_mu A_nu` term forces its tensor to zero.
At degree three, integration by parts and the linear Ward identity
make the tensor of `tr A_mu partial_nu A_rho` completely antisymmetric;
the nonlinear identity fixes the cubic completion coefficient to `2/3`.
Thus four constant-one-form Chern--Simons possibilities must be
considered before imposing global gauge invariance. Degree four has
all symmetric curvature pairs: the transverse quadratic kernel
determines an antisymmetric-pair curvature tensor, while its totally
antisymmetric four-index part is the independent orientation-odd
channel. That last channel is retained in the twenty-one terms.
Two fermions with curvature have dimension five, and four fermions
have dimension six; source-free odd degree is forbidden by parity.

The direct low-degree algebra and the full large-gauge exclusion of
the four bulk Chern--Simons coefficients are in Section 7 below.
They do not discard finite-volume artifacts from the output.

## 4. Exact coefficient tests on the actual large tori

Use the source-independent finite tests of
`stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md`,
now on this actual overlap output. Their validity uses (6)--(7), not
the Wilson fermion action or a Wilson Gaussian convention.
Use their actual full twelve-coordinate trace and all shortest torus
lifts with equal weights, retaining the sign `(-1)^(n_0)` of a lift
through `n_0` temporal periods. Applied to the full retained quadratic
`chi^T C M(x,y) chi/2`, these define the exact trigonometric interpolant
`M(p)` and the mass/derivative tests

\[
 \frac1{12}\operatorname{Tr}_{s,c}(\Gamma^\dagger M(0)),
 \qquad
 \frac1{12i}\operatorname{Tr}_{s,c}
               (\Gamma^\dagger\partial_{p_\mu}M(0)).         \tag{8}
\]

For periods at least nine these are an exact left inverse on the
forty-six fermion representatives: a mass has constant symbol, and
the stated derivative has symbol `i sin(p_mu)`. The complete twelve-
coordinate Clifford trace makes the response diagonal. The vacuum
test is the actual scalar output at identity divided by the actual
number of coarse sites. From the complete coefficient norm and
`|r|_1<=|X|-1`,

\[
 |m_\Gamma|\le\epsilon/2,\qquad
 |z_{\Gamma,\mu}|\le\epsilon/(2a).                          \tag{9}
\]

For the twenty-one gauge terms use the exact actual SU(2) link probes
and rational inverse saved in
`stage40_connected_20261124/extraction/finite_cutoff_gauge_probes_certificate.json`.
Their index labels `0,1,2,3` identify the same ordered four directions;
if gamma indices are printed `1,2,3,4`, only the labels shift by one.
Their generator remains `T=-i sigma_3/2`; every test is a derivative
of actual links `exp(t k_e T)`, without a new physical normalization.
For the clover sums of the integer leaf fluxes and their cubes,

\[
 [t^2]O_{pq}=-\frac1{32}\sum_x L_p(x)L_q(x),\qquad
 [t^4]O_{pq}=\frac1{768}\sum_x
                   \{L_p(x)M_q(x)+M_p(x)L_q(x)\}.            \tag{10}
\]

Twenty quadratic rows and one fourth row give the exact full-rank
response. The integer determinant before row factors is
`-10742059174401492185948648034777600`; the missing orientation-odd
combination at quadratic order has fourth response `-13/128`.
The sum of absolute inverse entries in the first twenty columns is

\[
 \frac{3226386384468975005831980553682744}
      {6993528108334304808560317730975}<462,
 \qquad \text{last column sum}=\frac{384}{13}<30 .           \tag{11}
\]

The checker in this packet replays the recorded actual link patterns
and both inverse identities, rather than trusting a printed rank.
Each probe changes links based at at most 81 sites. The *real* jet
norm therefore gives `[t^n]` bound `81 epsilon rho^(-n)` for `n=2,4`.
Combining with (11) proves

\[
 \sum_{p\le q}|c_{pq}|
       \le81\epsilon(462\rho^{-2}+30\rho^{-4}).              \tag{12}
\]

This argument needs only real derivatives through order four and
their actual bounds. It does not use analyticity of the collar.
The coefficients are from the actual volume and actual full scalar
logarithm; no flat-background determinant alone is substituted.

## 5. Exact normal form and every higher fermion degree

Subtract the vacuum and the sixty-seven gauge-invariant lattice
representatives with coefficients (8), (10)--(12) from the *entire*
physical logarithm. The remainder is defined by exact subtraction,
so all 68 specified tests vanish and the full output is exactly the
sum of those terms and that remainder. Its actual gauge/source
transformation identity is preserved. No individual frozen-base
atom was assumed invariant by itself.

The triangle inequality, (5), (9) and (12) give

\[
\begin{aligned}
 \|\text{remainder}\|
 \le\epsilon\big[&2+72e^a+(4320/a)e^{3\rho+2a}\\
 &+101250e^{12\rho+17a}(462\rho^{-2}+30\rho^{-4})\big].    \tag{13}
\end{aligned}
\]

The norm here is the same full-source real-jet norm as in Section 2,
after the stated reserve reduction; (5) bounds those finite jets.
Every original-source coefficient and every retained degree at least
three is unchanged by the subtraction. Thus for `0<h_chi<=2`,

\[
 \|\text{retained degrees}\ge n\|
       \le(h_\chi/2)^n\epsilon\quad(n\ge3),\qquad
 \|\text{source-free retained degrees}\ge4\|
       \le(h_\chi/2)^4\epsilon .                            \tag{14}
\]

Mixed odd retained degrees, full contacts, zero-mode saturation,
all higher gauge dependence, every winding and all field-dependent
scalar factors remain. The effective action has not been replaced
by its conditional mean quadratic matrix. Equation (13) is a
bounded exact remainder, not a claimed irrelevance gain.

## 6. Smaller tori and genuine operator dependencies

On a torus with a period below nine, use the exact dependent-basis
prescription in Section 5 of the same source-independent extraction
note. Its physical restriction uses at most 26244 links in the
actual periodically identified patch and the fixed rational Cayley
coordinates

\[
 U_e(w)=\frac{(1-w_e\cdot w_e)1+2i w_e\cdot\sigma}
                              {1+w_e\cdot w_e}.              \tag{15}
\]

These are coefficient-test coordinates only. Use real jets through
degree `419904=16*26244`, supplied at that fixed finite order by the
real-jet theorem. The absence of a uniform radius for all orders
does not prevent a theorem at this specified finite order.

The degree cutoff is sufficient because multiplication by
`prod_e(1+w_e dot w_e)^8` converts every representative combination
to a polynomial of degree at most 419904. All response entries
belong to `2^(-16) Z[i]`, and a nonzero minor of order `r<=67`
has determinant absolute value at least `2^(-16r)`. Choose the
lexicographically first maximal independent columns and rows;
solve exactly by the adjugate. Dependent coefficient *labels*
are set to zero, not physical modes. This is an exact left inverse
on the actual independent operator span.

Let `epsilon` now be the complete real-jet budget at that fixed
order and let `rho_C>0` be the actual Cayley mark radius obtained
by the finite real chain rule. With

\[
 B_0=2^{20}11^4\,24^{419904},\qquad
 C_{\rm small}=6561\,68^2\,67!\,2^{1088}B_0^{67}
                                   \rho_C^{-419904},         \tag{16}
\]

the exact response/cofactor argument gives sum of all nonconstant
coefficients at most `C_small epsilon`, enlarging the constant
if `rho_C>1` by replacing it with `min(rho_C,1)`. The remainder
is bounded by `epsilon[2+C_small max(5)]`, with the three numbers
in (5) as the maximum. All constants are finite and independent
of the surrounding volume. No large-torus rank is assumed on a
small torus. No 419904-order numerical differentiation is claimed;
the finite-degree sufficiency and determinant lower bound are
algebraic proofs.

## 7. Bulk classification and the four Chern--Simons possibilities

The marked overlap chunk construction uses local finite polynomial
entries and fixed smooth local guards. The hard fiber, forest, Haar,
collar, AP paths, Gaussian split and logarithm all have translation-
covariant finite labeled rules. At identity coarse links, the
stationary-center derivatives through any fixed order are sums of
the exact inverse/local-vertex trees in the real-jet supplier.
Resolve each inverse into its convergent finite-chunk series, retaining
the whole declared support of each chunk. Thus every contributing
jet has an actual finite connected labeled graph with a uniform
positive support reserve. Neither exterior-volume normalizers nor
torus-only cancellation is used in a graph coefficient.

The same graph defines its value on the integer cover. A graph whose
entire connected declared support has diameter below one quarter
of the smallest period embeds without a periodic identification and
has exactly the same coefficient. The uniform large-graph majorant
bounds the unmatched rooted tail by `2 K_k(g) exp(-b L/4)`, for
some `b>0`, after the same fixed-order moment reserve. Here `K_k(g)`
is the actual finite real-jet bound of the full output, including (2).
AP signs cancel on contractible scalar paths and remain on windings.
This constructs genuine volume-independent *bulk jets*; it does not
identify a finite-volume functional with the cover limit.

The full scalar output is the logarithm of a positive compact
lifted scalar integral, so it is real and exactly invariant under
every finite gauge transformation. The direct Ward calculation of
`summed_scalar_ward_and_chern_simons.md`, Sections 1--2, is applicable:
it uses only these summed jets, full SU(2) color, and gauge invariance.
For clarity its degree-three variation is exactly

\[
 \delta\operatorname{tr}\left(A\wedge dA+\frac23 A^3\right)
                       =d\operatorname{tr}(\omega,dA),       \tag{17}
\]

and the degree-four transverse kernel reconstructs its curvature
tensor by the four second-momentum-derivative terms with coefficient
`1/6`; their contractions give `2K+K+K+2K=6K`.
These are source-independent finite polynomial identities, not
imports of a Wilson dynamical theorem.

Use the explicit smooth degree-one SU(2) gauge transformation in
Sections 3--4 of that note. Its integrals are exactly

\[
 \int_{T^3}\operatorname{tr}(h^{-1}dh)^3=24\pi^2,
 \qquad \int_{T^3}{\rm CS}(h^{-1}dh)=-8\pi^2 .              \tag{18}
\]

Its actual mesh links `h(x/L)^(-1)h((x+mu)/L)` have identity
plaquettes and are related to the identity by an allowed periodic
gauge transformation, retaining temporal AP fermions. On these real
links the fourth-order *real* Taylor remainder, with the root and
displacement moment bounds already proved, is bounded after the
volume sum by a constant `K_h(g)` independent of `L`.
Only derivatives through finite order and the stated smooth norm of
`h` are used: the integral remainder is `t^4/3!` times the integral
of `(1-s)^3` times the actual fourth derivative. The source note's
Cauchy estimate is replaced by the actual real-jet bound from
Section 2. Periodic quadrature and the finite displacement expansion
use finitely many additional real jets, supplied by the same theorem.

Consequently for each of the four possible bulk coefficients,

\[
 0=-8\pi^2 L c_\nu+R_L,\qquad
 |R_L|\le K_h(g)+4K_k(g)L^4e^{-bL/8}.                        \tag{19}
\]

Divide by `8 pi^2 L` and take the limit. This proves all four
`c_nu=0`. An imaginary quantized scalar-log jump is excluded by
the actual positive real scalar branch. Finite-volume artifacts
and the orientation-odd *dimension-four* curvature channel remain
in (13); no finite-volume coefficient is falsely set to its bulk
limit.

## 8. Literal C13 scope and remaining physical obligations

The list and fixed matching map cover every actual local tensor
through dimension four, without attributing microscopic rotational
or axial symmetries to a forest output. Equations (2)--(4) and
(9)--(16) bound the running coefficients and the complete remainder
after the actual compact gauge integral. Equation (14) retains and
bounds every higher fermion and physical-source degree.

This is a candidate complete C13 at the same actual first-step
scope used by the frozen criterion: no extra all-orders holomorphic
condition is introduced. A distinct review must check the full
real-gas and real-jet input and the cover argument, in addition to
the exact finite coefficient tests. No critical tuning, positivity,
source-integrability limit, continuum theory, or next-step input
membership is claimed by this extraction.
