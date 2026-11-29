# Original-cut signed mass response: two exact non-Abelian fields

29 November 2026, America/New_York. Original Wilson–Majorana route.
Human operator: Li Botao. Calculation and integration: ChatGPT,
GPT-6 Astra Pro, `/root`; distinct internal AI analytic reviews by
`/root/signed_cut_29`, `/root/acceptance_29`, and, for the integrated
response scope, `/root/mass_response_29`.

Scientific input: PR 166,
`6e6b8a885167a7d4005d531344b4b8f713c34380`.
The independent branch is `work/149-signed-mass-response-20261129`,
explicitly stacked on `work/149-joint-rg-defect-20261126`.
This packet changes no scoring ledger, accepted criterion, parent
proof, or parallel packet.

## Proved

The [complete calculation](original_cut_mass_response.md) evaluates
the unchanged current coefficient at the original cut
`3|N`, `N>=36`, `t=N/3`. For the constant original links

\[
U_0=I_2,\qquad U_i=(3I_2+i\sigma_i)/\sqrt{10},
\]

it proves exactly

\[
c_2(t;0;U)=\frac{486}{875}
\frac{((11-6\sqrt2)/7)^t+((11-6\sqrt2)/7)^{N-t}}
 {1+((11-6\sqrt2)/7)^N}>0,
\]

\[
\partial_m c_2(N/3;0;U)
>\frac{11-5\sqrt2}{7\sqrt2}\,c_2(N/3;0;U)>0.
\]

For the constant original links

\[
U_0=I_2,\qquad U_i=(I_2+i\sigma_i)/\sqrt2,
\]

it proves

\[
c_2(t;0;U)=2\,
\frac{((7-2\sqrt{10})/3)^t+((7-2\sqrt{10})/3)^{N-t}}
 {1+((7-2\sqrt{10})/3)^N}>0,
\]

\[
\partial_m c_2(N/3;0;U)
<-\frac{\sqrt{10}+11}{3\sqrt{10}}\,c_2(N/3;0;U)<0.
\]

All three colors are active in both complete source rows. All four
spinor positions, every clover leaf, the full Wilson operator and
both antiperiodic thermal images are retained. The exact original
free-boundary cube gaps are respectively

\[
\frac{21-\sqrt{433}}{20}>\frac1{200},\qquad
\frac{5-\sqrt{17}}4>\frac15.
\]

For `beta>=4`, these fields lie in the interior of the actual
coefficient-uniform good event wherever its geometry `2R+2<N`
holds. The original theorem's stated unit-coupling tail is one
such domain. This good-event claim is not asserted at `N=36`.

At the two exact fields the electric current vanishes and
`delta(0;U)=0`. The strict signs nevertheless persist in nonempty
open good-event sets with `delta(0;U)!=0`: the original analytic
determinant has the already proved nonzero pure-electric witness,
so its zero set cannot contain either open neighborhood. Scalar
reality is proved using the original full Majorana conjugation.

This invalidates a uniform conditional monotonicity premise even
for the actual separated coefficient on regular good fields.
It does not orient the gauge-integrated Ward numerator.

## Complete source response retained

The [integrated response calculation](mass_response/complete_integrated_mass_response.md)
expands the existing original mass insertion with its full Pfaffian
score, the full `D_W^(-2)` insertion, the original electric-current
column and the normalization derivative. At kernel strata its
combined polynomial minor derivative is retained. The original
four- and six-gluino breaking response is included. In particular,

\[
\hat s_i^\Sigma+\hat b_i^\Sigma+m\hat c_i^\Sigma=\hat c_i.
\]

The right side is the derivative of the explicit bare mass in the
Ward identity. It is not a source–probe contact at the separated
cut. The complete products retain two independent gauge histories.
These response identities are inherited identities expanded and
checked here, not a second completion claim.

## Verification and independent review

From this packet directory, with SymPy 1.14.0:

```sh
python3 -I -B verify_packet.py --replay
```

The declared exact checks are four primary temporal-response
groups and two independently authored sets of three review
groups. Their count is `4+3+3=10`; immutable-source integrity and
review-binding checks are recorded separately. Exact temporal
inverses and derivatives are checked at `N=36` and `N=39`.
The proof supplies the arbitrary-period inequalities. No original
four-dimensional compact gauge integral is numerically evaluated.

- [Full original-cut analytic review](signed_cut/review_original_cut_mass_response.md).
- [Independent cube, reality and density review](acceptance/good_event_and_density_review.md).
- [Independent integrated-response review](signed_cut/review_complete_integrated_response.md).
- [Limited independent review of the main integrated scope](mass_response/review_main_integrated_scope.md).
- [Original acceptance audit](acceptance/whole_packet_acceptance_review.md).

These are distinct internal AI reviews. They are not external
human refereeing or formal proof-system certificates.

## Original acceptance remains open

The [unchanged acceptance contract](acceptance/acceptance_contract.md)
requires actual masses with

\[
|m_N|\le\frac1{2592},\qquad
g_N^2=\frac{K_0}{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\]

Neither integrated endpoint sign nor an admissible residual
sequence is proved here. The new conditional signs cannot be
averaged without the complete connected Pfaffian score and cannot
replace the electric-current mixed readouts. The separate
acceptance audit assigns **zero new completion credit**:

\[
\boxed{\frac{1011}{25}=40.44.}
\]

The next required estimate is a signed comparison of the complete
integrated numerator at this same cut, or an actual regular-mass
construction satisfying the original scaled residual limit.

