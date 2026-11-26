# Complete physical-source normalization interface

**24 November 2026. Human operator: Li Botao.
AI author: ChatGPT, GPT-6 Astra Pro, operator-extraction agent.**

| Item | Exact record |
|---|---|
| Task | stage45-complete-interface-20261124 |
| Live task | [Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74), bounded child of [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72) |
| Route | Wilson–Majorana |
| Milestone | C14, weight 2, unchanged acceptance |
| Canonical input | a573a6a4aab8412655530317e6e4fae2dac7e617 |
| Input tree | c938d6df1f4907cc62a864e23e037947d3389358 |
| Branch | codex/n1-stage45-interface-20261124 |
| Bounded authoring scope | n1/research/stage45_interface_20261124/sources/ |
| Current scientific conclusion | Exact normalization-interface theorem and complete contact dictionary; no C14 completion or score increase |

## 1. The unchanged target and first missing estimate

The pinned C14 acceptance is:

1. “Prove the physical-resolution infrared/source integrability
   estimate actually needed for the chosen observables and blocking norm.”
2. “Retain near-zero quartets and topological saturation; use weighted
   source coefficients or a valid low-moment/resolvent criterion.”
3. “For the chiral-pair route, control the near-zero expectation ratio
   and separated profile factor, or replace that route by another
   proved normalization mechanism.”

The current Wilson gap is physical normalization on a mass domain
containing the interacting critical trajectory, for the actual
complete source and blocking norm. The accepted C12/C13 component and
the source-free positive thermal trace do not supply this estimate.
The full signed critical trajectory itself remains a separate
tuning obligation.

## 2. What this packet proves

Let \(J\) be any complete unnormalized coefficient of the original
source polynomial and \(M\ge\sup|J|>0\). The
[polynomial-spectator theorem](polynomial_spectator_duality.md)
constructs
\[
 A_n=\frac{\overline J}{M}
       \sum_{k=0}^{n}\frac{\binom{2k}{k}}{4^k}
                      \left(1-\frac{|J|^2}{M^2}\right)^k ,
 \qquad
 \|A_n\|_\infty\le1,
 \qquad
 0\le |J|-A_nJ\le
             M\frac{\binom{2n+2}{n+1}}{4^{n+1}}
             \le\frac{M}{\sqrt{n+2}} .
 \tag{1}
\]
These witnesses are finite polynomials in the original compact link
coordinates. They remain defined on every zero of \(J\).
The complete finite coefficient norm has an exact dual description
using one such polynomial spectator per coefficient. In particular
\[
 \sup_{\substack{A\ {\rm invariant\ polynomial}\\
                         \|A\|_\infty\le1}}
                 |\langle A\rangle_m|
       =\frac{Z_{\rm abs}(m)}{Z_m},
 \qquad |m|\le1/2592 .
 \tag{2}
\]
All sources, the empty coefficient, near-zero sectors and saturation
coefficients remain. Equations (1)–(2) do not prove divergence or
uniform boundedness of the physical ratio.

The [complete-history theorem](complete_history_transport.md) proves:

- Exact polynomial duality survives every normalized gauge/Majorana
  history when original spectators are transported as decorated
  densities.
- Every simultaneous cross-level source contact is retained. At
  levels \(j<k\), its covariance is exactly
  \[
    \frac{1-3^{-j}}2\,3^{-(k-j)/2}
          C^{-1}(Q_{k-1}\cdots Q_j)^T.
  \]
- At one final physical scale \(R\), the complete retained contact and
  its inverse each have norm
  \[
    \prod_x\left(1+\frac{1-b^{-1}}{2R^3}\rho_x^2\right)^6
       \le \exp\!\left(\frac3{R^3}\sum_x\rho_x^2\right),
       \qquad b=3^J .
  \]
- The exact same-physical-trace sufficient condition is a bounded
  complete projective sum of actual time-slice insertion norms.
  Charged words retain the actual sector ratios; their existing
  signed-mass upper bound includes \((1-|m|)^{-6V}\).
- The direct sum of endpoint block norms of the actual mean source
  \(R^{-3/2}b^{-1/2}Q_b\) is exactly \(a^{-3/2}\). Thus the admitted
  reference's entrywise path budgets do not themselves prove a
  uniform physical-resolution bound.

A fixed analytic coefficient/support norm is different from a
compact-supremum norm. The polynomial theorem gives both the actual
degree bound and a quantitative lower analytic-radius cost at an
explicitly assumed regular zero. Neither the accepted analytic
norm nor the required physical source norm is silently replaced.

## 3. Concurrent and prior results are preserved

The original
[signed-mass boundary](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)
already proves the scalar lower bound in the absolute source norm.
The canonical
[physical-resolution transfer theorem](../../stage35_20261124/sources/physical_resolution_transfer_bound.md)
already proves the same-measure slice-local source and projective
word bound, with full coincident contacts. This packet imports that
theorem and does not claim a second independent C14 closure from it.

The concurrent [PR 73](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/73)
at 666f5a0dbfa2b79e97d8958f76fa791bce7504b5 proves the scalar
supremum using smooth analytic spectators, its sharp error, and exact
decorated blocking. The common scalar normalization necessity is
explicitly shared. Our added content is the finite polynomial
witness with degree/error accounting, all source coefficient
duality, analytic-radius cost, simultaneous full contact dictionary
and the finite certificates below.

The signed mass windows inspected for this task remain distinct:

| Immutable comparison | Proved domain/result relevant here | Remaining distinction |
|---|---|---|
| [PR 59](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/825da8f179f0e41db6c58229d1a56bf635ad012a/n1/research/wilson_low_band/README.md) | A shrinking signed window with \(\sigma>11/4\), complete fixed-degree saturated minors, and separated odd-cluster vanishing on its specified running-coupling sequence. | It does not locate the interacting critical trajectory or give the required complete coincident-composite closure. |
| [PR 61](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a44ebc9390f7c99a4be9e8adf090a20d219eef2/n1/research/wilson_bare_coupling_window/README.md) | The explicit per-link-degree constant \(c_d>0\) gives a signed window \(|m|\le c_dg^2/2\) and its actual absolute-to-signed comparison. | Containment of the physical critical mass in that small window is not proved. |
| [PR 64](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/88f1891ae032b842649df4456ab73ad47d77da05/n1/research/wilson_one_loop_mass/README.md) | The formal infinite-volume unclovered mass coefficient satisfies \([g^2]m_{\rm crit}<-9/20\). | It is not a nonperturbative tuning theorem with a controlled remainder. |
| [PR 66](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ecf4bf18270a3bc73b8352c063baa08c694e0895/n1/research/wilson_local_gauge_marginal/README.md) | Complete finite-range gauge/source approximations and odd physical correlation vanishing on \(-c_dg^2/2\le m\le1/2592\), with its stated volume/coupling conditions. | A physical sequence with the covered nonzero odd limit must leave that window. Its vanishing result is not a substitute critical normalization theorem. |

No comparison result is silently extended to the unknown critical
trajectory. The separate parent packet and the concurrent signed-gap
packet retain their existing ownership and file scopes.

## 4. Exact certificate and executed command

Run from the repository root:

    python3 -I -B n1/research/stage45_interface_20261124/sources/verify_polynomial_source_interface.py

The [program](verify_polynomial_source_interface.py) uses only exact
standard-library rational arithmetic. Its
[certificate](polynomial_source_interface_certificate.json) records:

| Executed check | Exact scope |
|---|---|
| Original Majorana source polynomial | 12 Majorana coordinates, 12 source tags, all 4,096 coefficients checked against full complementary Pfaffians; 64 nonzero and 4,032 zero |
| Two-level complete blocking | 12 coordinates at each of three levels, all 36 source tags; 1,152 individually checked coefficients across six complete factors and three signed/zero/positive mass controls |
| Full tensor identity | Every \(2^{36}\) source subset is covered by multiplying the six exact factor identities; these subsets were not individually enumerated |
| Binomial identities and bounds | 774 exact recurrence, sum and induction checks |
| Rational pointwise inequalities | 2,210 checks of the complete polynomial witness and error on the specified rational grid |
| Exact Haar witnesses | 17 complete polynomial integrals; the degree-11 bounded witness has normalized pairing \(849505/839808>1\) in the stated twelve-coordinate algebraic control |
| Contacts | Exact \(4/9\), \(40/81\) and cross contact \(4/27\); 24 depth recurrences |
| Physical row arithmetic | Nine exact squared identities for the full endpoint row budget |

The zero-scalar control has full 36-source top coefficient
\(16777216/282429536481\), which is retained. These controls do not
replace the Wilson thermal action or demonstrate critical
cutoff/volume/depth uniformity. The analytic statements rest on their
written proofs and separately attributed scope reviews.

## 5. Handoff

The proven route to a stronger physical estimate is now explicit:
bound the complete gauge-integrated absolute source norm, or show
that the actual complete history pullback has a uniform physical
time-word cost on the interacting mass trajectory while preserving
all original observables and contacts.

This packet proves neither that uniform cost nor the physical
partition ratio bound. It does not alter the ledger, acceptance
criteria or accepted Wilson score 40. Separate reviewers should
audit the positive-denominator domain, source-coefficient dual
class, full cross contacts, charged-sector factors and the precise
tensor scope of the finite verification.
