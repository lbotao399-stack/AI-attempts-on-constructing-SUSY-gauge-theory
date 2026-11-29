# Complete mass enclosures at the prescribed coupling

Input: [PR 209](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/209),
`aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
Issue 149, `cliff40-15`, original theta-zero Wilson–Majorana B08.3.
Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Independent branch: `work/149-fixed-coupling-mass-20261129`, stacked on PR 209.

**New result:** complete coefficientwise upper bounds and explicit mass
variation bounds for the original integrated numerator and determinant
at the prescribed coupling. **No actual signed candidate or regular
small-residual mass is certified. Reviewed score remains 40.44; target
40.48 is not reached.** No ledger or acceptance criterion is changed.
PR 210 is a separate lane and is neither imported nor modified.

## 1. Actual physical coefficient bounds

Retain the original `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and

\[
g_N^2=\frac1{\log N},\qquad \beta_N=4\log N.
\]

The hatted currents are the original raw compact integrals. Their complete
Pfaffian and source insertions define

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1,
\qquad \mathfrak m_N=P/\widehat\delta.
\]

Each product uses separately integrated histories. `Z_m` is the original
positive partition at the fixed real base mass, held fixed in the mass-shift
coefficients. The inherited comparison quantity is
`b=beta+N^(-1) log(Z_abs/Z_m)`, where `Z_abs` is the absolute-Pfaffian
partition used only in this upper bound. At the prescribed coupling,

\[
\frac b\beta\le
1+\frac{3}{2N(1+m)\log N}
 +\frac{3N^3\max(0,-m)}{(1+m)\log N}.
\]

With `z` the original complex mass shift and `[z^k]` its coefficient,
the new direct coefficient theorem gives

\[
\boxed{
\frac{\max\{|[z^k]P(m+z)|,
|[z^k]\widehat\delta(m+z)|\}}{Z_m^2}
\le2^{45}N^{10}\left(\frac b\beta\right)^4
\binom{12N^4}{k}(1+m)^{-k}.
}
\]

The proof bounds each complementary exterior coefficient before taking
the complete physical trace. The middle gauge derivative uses one fewer
exterior degree; both pairing-endpoint derivatives remain. Every ordered
mass allocation over exactly `N` density positions is summed. The current
replaces its original density position, so no extra two positions are
introduced. Both adjacent current half-steps and both thermal arcs remain.
The exact two-history convolution gives the stated binomial coefficient.

This coefficient bound cannot be inferred merely from a radial norm bound.
The finite negative control `|4z|<=(1+|z|)^2`, with coefficient `4>2`,
checks that distinction. The proof uses the full coefficient structure.

[Complete physical proof](response/raw_polynomial_mass_enclosures.md)
· [Exact input identities](response/source_registry.json).

## 2. Fixed-coupling determinant and slope transport

Finite summation gives, for every complex mass shift,

\[
\frac{|\widehat\delta(m+z)-\widehat\delta(m)|}{Z_m^2}
\le2^{45}N^{10}\left(\frac b\beta\right)^4
\left[\left(1+\frac{|z|}{1+m}\right)^{12N^4}-1\right],
\]

\[
\frac{|P(m+z)-P(m)-zP'(m)|}{Z_m^2}
\le2^{45}N^{10}\left(\frac b\beta\right)^4
\left[\left(1+\frac{|z|}{1+m}\right)^{12N^4}
-1-\frac{12N^4|z|}{1+m}\right].
\]

The prime denotes the raw mass derivative. The proof also gives its exact
variation bound. The [rational evaluation](response/rational_mass_variation_bounds.md)
uses successive-term ratios to bound all three complete sums without
expanding a polynomial of degree `12N^4`. It retains the exact fixed
coupling; the rational logarithm bound changes only the upper budget.

At `N=36`, `m=0`, the proved budget is exactly

\[
2^{41}73^4 36^6=135936557435173828674560458752,
\qquad 12N^4=20155392.
\]

These are physical upper-bound constants, not an evaluation of the
integrated numerator, slope or determinant.

The [local deduction](acceptance/local_certificate_scope_review.md)
shows how actual central value, raw-slope and determinant enclosures
would yield either opposite endpoint signs with determinant exclusion,
or a direct regular residual bound at a trial mass. The Taylor endpoint
method does not require monotonicity or uniqueness. The accompanying
arithmetic implementation rejects missing determinant margins and keeps
`physical_candidate_verified=false` for every auxiliary test.

## 3. Complete response and remaining physical input

The original mass insertion is `Sigma=(1/2) sum_x lambda_x^T C lambda_x`;
its superscript means insertion before the full integral. The raw slope is

\[
P'=-\widehat s_2^\Sigma\widehat\tau_1
-\widehat s_2\widehat\tau_1^\Sigma
+\widehat s_1^\Sigma\widehat\tau_2
+\widehat s_1\widehat\tau_2^\Sigma.
\]

It must be distinguished from the connected normalized derivative:

\[
\partial_m(P/Z_m^2)
=P'/Z_m^2+2(P/Z_m^2)\langle\Sigma\rangle.
\]

The second term cannot be deleted on an uncertified candidate interval.
All Pfaffian-score terms and the full breaking-source insertions remain;
no fixed-field sign or generic-coupling theorem supplies a central value.

The missing physical data are still actual signed enclosures of

\[
P(m)/Z_m^2,\qquad P'(m)/Z_m^2,\qquad
\widehat\delta(m)/Z_m^2
\]

at a useful candidate and at `beta_N=4 log N`, or a different complete
physical existence argument. The new upper bounds do not provide such
data. The [common-zero investigation](regularity/fixed_coupling_regular_mass_research.md)
retains the full mass-inserted electric direction and records why its
orientation remains undetermined; those formulas are inherited consequences
and receive no new group or completion count.

No actual endpoint integral, admissible root, or regular residual family
was obtained. In particular, no full physical `N=36` integral was performed.
A complete residual tail may use inherited regular masses for its finite
prefix; an all-period endpoint leaf still needs its stated cutoff coverage.
The [acceptance audit](acceptance/fixed_coupling_acceptance.md) preserves
all these original distinctions. Awarded increment: exactly zero.

## 4. Review and reproducibility

- Physical proof author: `/root/fixed_response_31`.
- Distinct analytic reviewer: `/root/fixed_regularity_31`, with the
  [signed review](regularity/review_raw_polynomial_mass_enclosures.md)
  and two exact coefficient/ordered-trace control groups.
- Coordinator `/root`: rational majorants and three exact local-arithmetic
  control groups.
- Distinct acceptance and local-arithmetic reviewer:
  `/root/fixed_acceptance_31`; see the
  [local scope review](acceptance/local_certificate_scope_review.md)
  and [verifier review](acceptance/verifier_acceptance_review.md).
- The inherited common-zero response calculation has a
  [separate response-author review](response/review_fixed_coupling_regularity.md).

These are internal AI reviews, not external human refereeing or formal
verification. The exact controls retain their auxiliary algebra scope;
they do not simulate an admitted physical lattice or evaluate its integral.

Commands executed from this directory:

```sh
python3 -I -B verify_fixed_coupling_bounds.py
python3 -I -B regularity/verify_coefficientwise_review.py
python3 -I -B acceptance/verify_local_enclosure_guards.py
python3 -I -B verify_packet.py --replay
```

The two scientific control programs pass `3+2=5` exact control groups.
The separate acceptance program passes 19 arithmetic boundary checks;
these are not additional scientific groups. Replays do not add groups.
The packet verifier checks immutable input copies, frozen file hashes,
the same five groups and the 19 boundary checks. The reviewed input score
stays `40.44`.
