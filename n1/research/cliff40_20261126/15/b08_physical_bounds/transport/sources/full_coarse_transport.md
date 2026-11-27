# Full coarse integration: local kernel transport and complete physical noise masks

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_coarse_integral`.
Task: Issue149 / `cliff40-15`, with the original Wilson B08 condition
of PR75, Claude Code (`claude-fable-5-2`). Main inspected:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`; parent PR166 packet:
`ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.

## Result and exact scope

Two actual-kernel statements are proved.

1. Changing `s` input links admits a coupling of **all original tags
   and all downstream noise** in which the two output fields differ
   on at most `4[2(R+L)+3]^4 s` links. Complete downstream source
   functions therefore have a local oscillation comparison with no
   exponential in the downstream coupling. The first coupling mark
   has an explicit mixed-oscillation bound; every higher mark is
   retained in a finite-volume bound.
2. After every retained Majorana field and every auxiliary coarse
   gauge field is integrated, each exact October noise-mask sector
   equals its explicit Bernoulli weight times the **entire original
   physical source polynomial**. This holds at every finite depth,
   including signed fine weights, lifted zeros, all original source
   degrees and all mass marks. The common factor cancels exactly from
   the raw physical Ward ratio and all its parameter derivatives.

The second assertion does not condition the physical theory or remove
a mask sector. It evaluates every sector of its unchanged integral.
It does not apply to an unsaturated effective density or to an output
coupling coordinate. The first assertion requires an actual downstream
source oscillation supplier for those uses. No determinant margin,
interacting critical trajectory, B08 completion or score change is
claimed.

## 1. Original normalized kernels

The immutable October sources are [Block](sources/Block.lean),
[Patch](sources/Patch.lean), and
[MatrixGroup](sources/MatrixGroup.lean), all at
`b379615f559643d30b49fb2e05e1efb83d755fc8`.
Keep the source's `StepData`, fixed `KernelChoices`, full finite site
and bond tags, probability Haar measures and its stated `Branches`
hypotheses. In particular, the normalized minimizing frame is unique
on its prescribed branch and the axial fallback is nonempty.
No new branch-existence theorem is assumed to have been proved here.

For input `V`, full tag `t`, and output `W`, the original gauge kernel is

\[
 K^{\rm g}_{\beta}(V,W)
 =\sum_t\operatorname{likelihood}(V,t)
   \prod_e
   \frac{e^{-\beta\,\mathrm{penalty}\,
       \mathrm{price}(W_e\mathrm{prediction}(V,t)_e^{-1})}}
        {\mathrm{penaltyZ}(\beta)}.                       \tag{1}
\]

The full likelihood is the product of the site's `frameMass` and the
conditional bond's `predictorMass`. These quantities, every selected
frame and every predictor are **independent of the variable `beta`**
when the source's kernel choices are fixed. They can be discontinuous
in the input field; no derivative across their branches is used in
the transport construction below. `chosen` gives the complete tag sum
one, and `noise_mass` gives normalization for each tag.

Haar translation writes the exact output as

\[
 W_e=v_e\,\mathrm{prediction}(V,t)_e,
 \qquad
 d\nu_\beta(v)=
 \frac{e^{-\beta\,\mathrm{penalty}\,\mathrm{price}(v)}}
      {\mathrm{penaltyZ}(\beta)}\,dH(v).                  \tag{2}
\]

The `v_e` are independent of each other and of every tag, conditional
on the input. Their law is independent of that input. For SU(2),
`price` is `1-ReTr(v)/2`, belongs to `[0,2]`, and equals half the
squared fundamental operator-norm chord.

The entire downstream polynomial can be regarded as a function into
its original complete absolute coefficient norm. More generally the
following estimates hold for bounded measurable functions into any
Banach coefficient space. For such a function `F`, define its one-link oscillation by

\[
 \operatorname{osc}_e F
 =\sup_{W,W':\,W_b=W'_b\ (b\ne e)}\|F(W)-F(W')\|.        \tag{3}
\]

The two-link oscillation `osc_{b,e} F`, for distinct links, is the
supremum norm of the four-term alternating difference obtained by
independently replacing those two links. These are norms of complete
polynomials; no coefficient, contact or spinor coordinate is removed.
Write the existing kernel integral explicitly as
`T_beta F(V)=integral K^g_beta(V,W) F(W) dH(W)`.

## 2. An explicit all-tag coupling

Suppose `V` and `V_tilde` differ on `s` positive input links.
Let `R=(J+3)L` be the original patch radius. Let `E` contain every
output bond for which an endpoint frame patch or connector path can
read a changed input link. The literal geometric count from
[the complete repair proof, (20)](sources/bad_alignment_pfaffian_repair.md)
is

\[
 |E|\le4[2(R+L)+3]^4s.                                  \tag{4}
\]

All winding reads are included. Periodic identifications only reduce
this integer-cover upper bound.

Construct a coupling in the original sampling order.

- At a site whose frame patch cannot read a changed link, draw one
  site tag for both inputs. Its two `frameMass` laws are identical.
  Its minimizing frames coincide by `frame_unique`; its axial frames
  coincide because every defining link is unchanged.
- At every remaining site, draw the two tags from their own original
  laws. An independent coupling is sufficient; tags of zero mass
  remain in their original finite sums.
- Conditional on these site tags, draw one common bond tag outside
  `E`. Both connector functions and their `predictorMass` laws agree.
  On `E`, draw the two bond tags from their own conditional laws.
- On every output bond draw one common `v_e` from (2), and use (2)
  separately with the two complete predictions.

Each marginal is exactly (1). Outside `E`, the two output links are
identical. On `E`, they may differ arbitrarily within SU(2). Therefore
a finite telescoping through the links of `E` proves

\[
 \boxed{\|T_\beta F(V)-T_\beta F(\widetilde V)\|
          \le\sum_{e\in E}\operatorname{osc}_e F.}         \tag{5}
\]

This comparison uses no ratio of downstream kernel densities and no
lower bound on an individual tag probability. It is valid on every
input for which the original branch hypotheses hold.

Equation (5) compares a common downstream function. If repairing the
input also changes its fermion/source factor, retain the exact split

\[
\begin{aligned}
 T_\beta F_V(V)-T_\beta F_{\widetilde V}(\widetilde V)
 ={}&T_\beta(F_V-F_{\widetilde V})(V)\\
 &+T_\beta F_{\widetilde V}(V)
              -T_\beta F_{\widetilde V}(\widetilde V).
\end{aligned}
\]

The first term still needs the complete input-dependent polynomial
comparison, including its changing rows and contacts; (5) bounds the
last two terms. The same exact split must precede every marked use.

For a strictly positive scalar downstream weight `w`, the same
coupling gives the relative comparison

\[
 \boxed{
 \frac{T_\beta w(V)}{T_\beta w(\widetilde V)}
 \le\exp\!\left(\sum_{e\in E}\operatorname{osc}_e\log w\right).
 }                                                       \tag{6}
\]

Indeed, paired configurations differ only on `E`, so their weight
ratio has the displayed pointwise bound before averaging. For the
previous radius choice `2(R+L)+3=51`, (4) is `|E|<=27060804 s`.
Thus a verified uniform downstream logarithmic oscillation would
supply the exact per-input-link price

\[
 a_{\rm eff}
 =\exp\!\left(27060804\sup_e\operatorname{osc}_e\log w\right),
                                                               \tag{7}
\]

independent of `beta_2`. This is the precise replacement for the old
fixed-terminal price `exp(54121608 beta_2 penalty_2)` per changed
input link. It does not assert that the full signed generated source
density has a positive weight satisfying (7).

## 3. Complete coupling and mass marks

At fixed original fields and fixed kernel choices, differentiating
(2) gives its **normalized** score

\[
 \partial_\beta d\nu_\beta(v)
 =-\mathrm{penalty}
  [\mathrm{price}(v)-\mathbb E_{\nu_\beta}\mathrm{price}]
       d\nu_\beta(v).                                    \tag{8}
\]

The subtraction is the derivative of `penaltyZ`; it is never omitted.
For a scalar `h` in `[0,2]` and a Banach-valued `f`, two independent
copies give

\[
 \mathbb E(hf)-\mathbb Eh\,\mathbb Ef
 =\tfrac12\mathbb E[(h-h')(f-f')].                         \tag{9}
\]

For such a scalar, `E|h-h'|<=1`: writing its distribution function as
`P(h<=t)`, the expectation equals
`2 integral_0^2 P(h<=t)[1-P(h<=t)] dt`, which is at most one.
Conditioning on the tags and every other noise coordinate in (8)
therefore proves the complete first response

\[
 \boxed{
 \|\partial_\beta T_\beta F-T_\beta\partial_\beta F\|
 \le\frac{\mathrm{penalty}}2
                   \sum_e\operatorname{osc}_e F.
 }                                                       \tag{10}
\]

The sum is over the original output links. It is supported where `F`
actually varies, and has no exponential in `beta`.

The coupling in section 2 is independent of `beta` except through its
common product noise. Apply (9) to the difference of its two complete
source functions. Varying a noise on `e in E` changes that difference
by at most `2 osc_e F`. Varying a noise on `b outside E` changes it by
at most `sum_{e in E} osc_{b,e} F`, by the same telescoping as (5).
Consequently

\[
\begin{aligned}
 &\|\partial_\beta[T_\beta F(V)-T_\beta F(\widetilde V)]\|\\
 &\quad\le
   \sum_{e\in E}\operatorname{osc}_e\partial_\beta F
   +\mathrm{penalty}\sum_{e\in E}\operatorname{osc}_e F
   +\frac{\mathrm{penalty}}2
       \sum_{b\notin E}\sum_{e\in E}\operatorname{osc}_{b,e}F.
                                                               \tag{11}
\end{aligned}
\]

This exhibits the needed connected downstream source response without
assuming that it has already been summed. Every mass derivative acts
on `F` in (5), (10), (11), since the original gauge kernel has no bare
mass dependence. If its input is differentiated along a moving field
chart, those field derivatives must also be included; the formulas
here use fixed original compact coordinates.

For completeness, every higher coupling mark has an explicit bound.
Let `n` be the number of output positive links. In the product noise,
the centered total price `sum_e(price(v_e)-1)` belongs to `[-n,n]`.
For a complex coupling increment of modulus at most
`1/(4 penalty n)`, its exponential has modulus at most `exp(1/4)<4/3`.
The normalized denominator has modulus at least
`2-exp(1/4)>2/3`. The normalized product measure thus has total
variation norm at most two on that disk. Its Cauchy coefficients give

\[
 \left\|\partial_\beta^j\nu_\beta^{\otimes n}\right\|_{\rm TV}
 \le2j!(4\,\mathrm{penalty}\,n)^j,\qquad j\ge1.           \tag{12}
\]

This is a finite-volume higher-jet bound, not a volume-uniform one.
All normalized score products and their contractions are included.
Leibniz and the common coupling give, for every `p,q>=0`,

\[
\begin{aligned}
 &\|\partial_m^p\partial_\beta^q
       [T_\beta F(V)-T_\beta F(\widetilde V)]\|\\
 &\le\sum_{e\in E}\operatorname{osc}_e
                              \partial_m^p\partial_\beta^q F\\
 &\quad+2\sum_{j=1}^{q}\binom qj j!
         (4\,\mathrm{penalty}\,n)^j
       \sum_{e\in E}\operatorname{osc}_e
                              \partial_m^p\partial_\beta^{q-j}F.
                                                               \tag{13}
\end{aligned}
\]

If `n=0`, the kernel is the identity and every kernel mark is zero.
Formulas (11) and (13) apply to the complete source polynomial or its
chosen full coefficient norm. They do not divide a signed source
integral by an empty blocked coefficient.

## 4. Every retained field and every noise mask

Use the original Majorana Gaussian block, including its scalar. At
one step, with the previous complete field `lambda` and the next
complete field `chi`, it is

\[
 3^{-6V_c}
 \exp\!\left[-\frac32
   \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^T C_c
   \left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].       \tag{14}
\]

Here `Q` is that step's original charge-compatible averaging map,
not a substituted coisometry. Berezin translation and the original
oriented measure give, for every compact input and every `lambda`,

\[
 \int d_C\chi\,(14)=3^{-6V_c}3^{6V_c}=1.                  \tag{15}
\]

In particular, integrating the complete final field first removes
the last Gaussian block exactly. Repeating (15) removes every
auxiliary Majorana field. This proof never inverts an intermediate
lifted matrix. It therefore includes its singular strata. The source
polynomial in the original fine fields remains unchanged, including
all original-original contacts that appear if a different integration
order is used.

Retain any finite number of original Grassmann source labels `eta`,
and the entire original polynomial insertion. Its raw physical source
integral is denoted `mathcal Z(eta)`, as in the preceding relative
response packet. It includes the full fine gauge integral, the
original Wilson action and every original Majorana coordinate. No
normalization by its empty coefficient is made.

At step `ell`, let `n_ell` be its number of output positive links.
For the original fundamental chord threshold `0<r_ell<2`, `p_ell`
is the exact one-link bad probability in (2). Let `A_ell` be the
exact set of bad noises, defined with the tag used on that bond:

\[
 \|v_{\ell,e}-I\|_{\rm op}>r_\ell.
\]

The masks are properties of the original auxiliary integration
variables, not fine-field curvature cutoffs. For an arbitrary fixed
finite family of these masks, the fully saturated and fully coarse
integrated source polynomial obeys

\[
 \boxed{
 \mathcal Z_{\{A_\ell\}}(\eta)
 =\left[\prod_\ell
    p_\ell^{|A_\ell|}(1-p_\ell)^{n_\ell-|A_\ell|}\right]
                  \mathcal Z(\eta).
 }                                                       \tag{16}
\]

**Proof.** First perform (15) at every level. Conditional on a fixed
input and complete tag, (2) gives precisely the mask probability in
brackets. It is independent of that input and tag. Sum every tag,
using `chosen`. Integrate the last coarse gauge field, then the
preceding one, in descending order. Each step produces its displayed
constant. The unchanged fine source integral is the final factor.
The argument is a coefficientwise finite Berezin identity followed
by integration of bounded functions on compact gauge spaces. It is
valid for signed physical coefficients without any positivity
assumption on the original Wilson Pfaffian. Every mask is retained;
summing (16) over all masks gives back the unchanged original
polynomial. The same proof applies with any fixed fine-field
indicator inserted, so it supplies no smallness of such an indicator.

For a specified set of `s` bad bonds, leaving the other noises
unrestricted, the corresponding complete source polynomial is exactly
`p^s mathcal Z(eta)` at that step. For at least one bad bond the factor
is `1-(1-p)^n`; for the all-good mask it is `(1-p)^n`. These statements
are exact coefficient equalities and have no factor `73^(12s)` or
downstream-coupling exponential.

This also specifies the physical specialization of (5): with the
original fine gauge and Majorana variables held fixed, the complete
auxiliary Majorana fibre integrates to the original fine insertion,
which has **zero oscillation in every auxiliary gauge link**. Its
transport error and every kernel-only coupling mark in (10)--(13)
vanish. This is not a claim that the conditional coarse density
obtained by first integrating the fine gauge fields is constant.
The conclusion concerns original physical insertions only. A source
on an auxiliary retained field before the fibre integration has a
different downstream function.

## 5. The marked physical comparison and its Ward identity

The bracketed factor in (16) is independent of the bare mass when
the blocking couplings are fixed. Therefore every mass insertion,
including all coincidence terms, obeys (16) after applying any
`partial_m^p`. For a coupling derivative, apply the exact Leibniz
formula to the bracketed factor and `mathcal Z(eta)`. All derivatives
of the original fine action and original source rows stay in the
latter; no coupling mark is inferred by differentiating a bound.

For a useful local marked-tail estimate, differentiate with respect
to the product `beta penalty`. The exact one-link tail satisfies

\[
 \frac{d p}{d(\beta\,\mathrm{penalty})}
 =-p(1-p)
   [\mathbb E(\mathrm{price}\mid\mathrm{bad})
      -\mathbb E(\mathrm{price}\mid\mathrm{good})].         \tag{17}
\]

The bracket belongs to `[0,2]`, because badness is the same as a
strict price threshold. Hence, for every specified `s>=1` bad bonds,

\[
 \left|\frac{d p^s}{d(\beta\,\mathrm{penalty})}\right|
 \le2s p^s.                                              \tag{18}
\]

The centered total price of these `s` noises has range `[-s,s]`.
Repeating the analytic-disk proof of (12), now with the bad event in
the numerator, gives every higher response

\[
 \left|\frac{d^j p^s}{d(\beta\,\mathrm{penalty})^j}\right|
 \le2j!(4s)^j p^s,\qquad j\ge1.                          \tag{19}
\]

Thus the local rare-event factor survives all marks; the bound is
independent of the number of unrestricted bonds. Derivatives with
respect to `beta` insert the corresponding power of `penalty`.
Mixed derivatives at distinct steps use the exact product in (16).
If kernel parameters are themselves functions of the physical mass
and coupling, their chain-rule derivatives of that product remain.

For the original six raw current amplitudes, (16) multiplies every
amplitude by the same factor. It consequently multiplies both the
raw Ward numerator and raw Ward determinant by the **square** of
that factor. At finite couplings each prescribed mask has positive
probability. Therefore the original Ward ratio is identical in every
fully integrated mask sector wherever its original raw determinant
is nonzero. All parameter derivatives of the ratio are identical,
including the fixed-output direction

\[
 \partial_m-
 \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta,
                                                               \tag{20}
\]

provided the **same original output coordinate** and its actual
derivatives are used. This algebra does not assert that extracting
an output coordinate from a mask-restricted effective density gives
that same coordinate. The original RC fixes the bare coupling;
the fixed-output prescription RC' remains distinct.

The original fine supersymmetry variation here is interpreted as the
weak derivative of the **complete tagged mask-weighted block**.
After the complete auxiliary integration it is zero: the integrated
factor in (16) has no dependence on fine gauge or Majorana coordinates.
For a precise distributional statement, pair with a smooth compact
test function of the original fine coordinates, use (16) before
integrating by parts, and obtain the derivative of an input-independent
constant. Radial indicators may also be approximated by smooth radial
cutoffs with the same input-independent one-link integrals, followed
by their dominated limit. That approximation does not smooth the
frame branch selectors. No individually defined product of their
distributional derivatives with mask derivatives is asserted. The
weak derivative of the entire tagged integrand includes all kernel,
moving-mask and branch-jump terms together. The original fine source
variation and action defect remain in their unchanged Ward identity.

## 6. Exact size of the inherited noise radius

The original cap from the alignment proof has radial integral

\[
 \mathrm{cap}(r)
 =\frac2\pi\int_0^r u^2\sqrt{1-u^2/4}\,du.
\]

For `0<r<=1`, its smaller cap obeys
`cap(r/2)>=r^3/(16 pi)`: on that interval the square root is at
least `3/4`, and the cubic integral gives the stated lower bound.
The original exact tail estimate thus implies, at the inherited
`r=1/8928`,

\[
 \boxed{
 p\le\min\{1,\,
 11386297516032\pi\,
 e^{-\beta\,\mathrm{penalty}/212557824}\}.
 }                                                       \tag{21}
\]

The constants are exactly
`16*8928^3=11386297516032` and
`8*8928^2/3=212557824`.
This is a noise estimate, with no fine-field good-set probability
silently included.

For example, if a positive downstream envelope actually supplies the
per-input-link price `a_eff>=1` in (7), the older repair multiplier is
`73^12 a_eff`. A sufficient finite-volume admission is

\[
\begin{split}
 \beta_1\,\mathrm{penalty}_1\ge212557824\,[
   &\log(11386297516032\pi)+12\log73\\
   &+\log a_{\rm eff}+\log(4n)].                         \tag{22}
\end{split}
\]

Then `p 73^12 a_eff<=1/(4n)`, `p<=1/(4n)`, and the complete
bad-mask generating-function ratio of the repair theorem is bounded by

\[
 \left(1+\frac{p73^{12}a_{\rm eff}}{1-p}\right)^n
 \le\left(1+\frac1{3n}\right)^n
 \le e^{1/3}<\frac32<2.                                  \tag{23}
\]

This is a conditional numerical implication. It does not prove the
positive envelope, the joint good gap, its fine-field complement,
or admission of the prescribed coupling sequence.

If this particular noise coupling equals the original bare
`beta_N=4/g_N^2=4 log N/K_0`, (21) reads exactly

\[
 p\le\min\{1,\,
 11386297516032\pi\,
 N^{-\mathrm{penalty}/(53139456K_0)}\}.                    \tag{24}
\]

This conditional substitution is not an identification of a later
running coupling with the prescribed bare one. Equation (16), unlike
an all-good probability estimate, does not require that any mask
probability approach one.

## 7. What this removes, and what it does not supply

The cross-family AI review on
[Issue149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149#issuecomment-7186958970)
identified the old fixed-terminal factor as noncontractive at
comparable successive couplings. Equations (5)--(13) implement its
downstream-integration suggestion with every original tag and a
specified oscillation norm. Equations (16)--(20) give the stronger
physical specialization after complete saturation.

The remaining suppliers are different and stay explicit:

- Fine-field bad events depend on the physical fine field. They do
  not have the input-independent Bernoulli law in (16).
- An unsaturated generated density or a genuine coarse observable
  can have nonzero oscillations. Its complete signed coefficient
  bounds and marked oscillation sums are not supplied by (5).
- The output coupling and its mass/coupling derivatives must be
  extracted from the actual unchanged history before using (20).
- The common mask factor and the common physical partition both
  cancel from the Ward ratio. Neither cancellation proves that its
  raw current determinant is nonzero, fixes its endpoint signs, or
  bounds its physical mass slope.

The original complete interacting source-factor comparison at the
current signal scale remains open. In particular this note does not
replace the full coarse integral by its identity-center estimate.
B08 is open; the accepted Wilson score remains 40.

## 8. Exact verification

Run `python3 -I -B verify_full_coarse_transport.py --check`.
The verifier checks exact finite tagged-kernel marginals with a common
noise coupling; complete two-step Berezin saturation for all twelve
spin/color source generators, including singular fine coefficients;
all finite mask sectors and their complete source factors; exact
Ward-ratio marked cancellations; the normalized score and local
two-link response identities; and the rational constants in the
tail/admission inequalities. Immutable source copies are checked
against their SHA256 and Git blob identities.

The finite fixtures check their specified algebra, not the actual
interacting lattice integral or uniform trajectory. The all-depth,
continuous-Haar, local-oscillation and analytic-jet statements are
proved above. No Lean declaration or external human verification is
claimed. A reviewer distinct from this author must review this scope.
