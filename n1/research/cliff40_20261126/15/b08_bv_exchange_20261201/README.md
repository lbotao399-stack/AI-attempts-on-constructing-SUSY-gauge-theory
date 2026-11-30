# Complete-history exchange and thermal bounds for the original signed mass

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual system: ChatGPT, GPT-6 Astra Pro, with the separately attributed
authors and reviewers below. Issue #149 / `cliff40-15`, original
Wilson–Majorana B08.3. Input PR #239:
`58e42f1cb86ce746158e9692ccaf0b878162cd7d`.

**The full signed numerator now has a finite thermal-Gram bound using
the actual current. A coupled determinant and original mass-quotient
certificate follows. No physical signed anchor, same-mass bracket,
determinant margin or admissible small-residual sequence is certified.**
Reviewed score remains `1011/25 = 40.44`; target 40.45 is unproved.

## Calculations

1. [Complete-history transfer exchange](exchange/complete_history_transfer_exchange.md).
   The two positive moment groups satisfy `M_+ - M_- = 8 P(0)`.
   Their full spinor tensor kernel retains both signs of the sum and
   difference of the two transfer gaps. At equal positive gaps its
   nonzero eigenvalues are `+sinh(tE)` and `-sinh(tE)`, each with
   multiplicity four. Exchanging the histories reverses both the
   kernel and the complete electric antisymmetric tensor. It does
   not sign their contraction. The original and staggered probes,
   gamma-zero weights and both squared-gap factors remain. An exact
   trial-remainder estimate uses the original `N^3 Z_N c2` norm.
2. [Complete thermal Gram](conditional/complete_thermal_gram_remainder.md).
   The extra squared norm of the full gamma-zero-weighted current is
   strictly below `2 c2/t`, with sharp scalar coefficient `2/t`.
   The positive three-column Gram gives a physical bound on `P`,
   without inverse-transfer estimates or an exponential cofactor
   envelope. It also sharpens the one-sided electric-row estimate
   by retaining the actual `G_+`.
3. [Same-mass determinant and quotient](residual/complete_same_mass_ratio_certificate.md).
   The complete magnetic column bounds the determinant error and
   the numerator error together. The resulting quadratic inequality
   keeps their covariance; its discriminant is calculated exactly.
   Its explicit positive-margin hypothesis and its required scaled
   residual limit remain unproved on the original physical family.

The existing notation is `G_+ = -partial_0^c c2`,
`A = -partial_0^c <chi^E,chi^E>_t`, and
`C = -partial_0^c Re<chi^E,chi^B>_t`. In that notation the new
unconditional numerator estimate is

\[
\boxed{
\frac{|P|}{Z_N^2}\le
\sqrt{\left[G_+^2+\frac{2c_2G_+}{t}-(\partial_0^c c_1)^2\right]
\left[A\bigl(-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr)-C^2\right]}.
}
\]

Every factor is an original complete physical contraction. The proof
retains every common-momentum block and the full four-spinor matrix.
No parity basis change or division by a current matrix element is
needed. Equal-eigenvalue contributions remain in `c2`; electric and
magnetic contributions at zero full-current matrix elements remain
in their complete source norms.

## Original acceptance and the remaining estimate

The family remains `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`,
`beta_N=4 log N`, and `J=ceil(64 log N)-2`. Both thermal arcs,
independent histories, all Pfaffian coefficients and singular charts,
the full Wilson insertion and scalar/source/cubic contacts remain.
The same-mass identity on `P=0` remains `delta/W=(A+C)/G_+`.

The transfer exchange does not provide a sign. The new thermal bound
is quantitative but does not provide the current-relative physical
comparison required by the determinant certificate. Neither its
positive-margin hypothesis nor an admitted sequence with
`N |P/widehat_delta| -> 0` is established. The original alternative
of an actual same-mass sign bracket and determinant exclusion remains
available. These sufficient certificates do not change acceptance.

The canonical incomplete leaves have weights `1/25`, `1/25`, and
`2/25`; there is no unfinished `1/100` leaf. A partial calculation
cannot award 0.01. No ledger, criterion, assessment, earlier proof,
direct Ward file, or PR base is changed.

## Distinct review and executed verification

- `/root/history_exchange`: exchange calculation and its exact verifier.
- `/root/conditional_witness`: thermal cancellation and source bounds;
  `/root` supplied the complete common-momentum three-column refinement.
- `/root`: coupled same-mass determinant/quotient calculation and verifier.
- [Exchange reviewer of the thermal estimate](reviews/exchange_thermal_review.md).
- [Thermal author’s distinct review of the quotient calculation](reviews/conditional_residual_review.md).
- [Author-independent acceptance review](reviews/acceptance_review.md),
  by `/root/acceptance_audit`, binds all three proofs and scripts and
  independently replays them.

These are internal AI reviews, not external human refereeing or
formal proof-system certification. There is no claim of a physical
spectral or Haar-integral evaluation. The finite checks contain
**3 exchange + 3 thermal + 2 quotient = 8 exact groups**; reviewer
replays and provenance checks add no primary groups.

Run with Python 3.12 and SymPy 1.14.0:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/verify_packet.py --replay
```

The manifest freezes packet files; input provenance pins inherited
source blobs in place without copying them into the packet. The
publication additionally preserves the complete input Git tree apart
from the declared discussion append and regenerated research index.
Hosted results are reported in PR #239 only after they are observed.

During construction, one auxiliary quotient-check fixture had exactly
zero numerator and therefore did not exercise its intended two signs.
The fixture was corrected before freezing; the polynomial proof did
not change. The separate reviewer’s own initial expected-sign check
and correction are disclosed in its review.

See [the work record](WORK_PACKET.md) for the exact branch, scope and
next estimate. New completion credit: **0**.
