# Anchored paired-mass test at the actual interacting current

Input: [PR 239 at a3332e6d445366384854f5ca3e9ce80ce0f28ff1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/239).
Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue 149, independent Wilson–Majorana BV/QME workstream.

**Result:** neither exact mass reflection supplies an anchor for the
original sources in the admitted mass window. The complete conditional
center pairing gives a rigorous but symmetric whole-law enclosure at
N=36 after division by the original actual current. It contains zero
and does not control a signed anchor. The remaining signed adjoint Haar
integral is retained explicitly. No transport is claimed from an
uncontrolled anchor. The reviewed score remains 1011/25 = 40.44;
809/20 = 40.45 is not established.

Keep exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta_N=4\log N.
\]

The hatted amplitudes are the original complete unnormalized integrals.
Thus \(\widehat c_2=Z_Nc_2>0\), and the original numerator and
determinant are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\]

## Exact calculation and its limit

The [reflection audit](reflection/complete_mass_reflection_anchor_audit.md)
retains the original Pfaffian orientation, spatial sums, gamma-zero
readouts and even/odd spin structures. The Wilson-preserving reflection
sends the cap to

\[
[-20737/2592,-20735/2592]
\]

and replaces the sink sums by fully spatially staggered sums. Its
numerator is even under that changed-source identity. Axial reflection
through zero instead retains every term of the finite insertion
\(e^{\lambda^TCW\lambda}\), where \(W\) is the original Wilson
difference. At m=0 the full numerator equals minus one-half the complete
two-history Wilson-insertion defect in equation (11) of that audit.
The unchanged vacuum and c2 insertion means do not cancel this source
defect. Testing m=0 as an anchor does not assert it is a critical mass.

The [conditional Haar calculation](haar/complete_conditional_haar_anchor_enclosure.md)
takes both centered electric boundaries and the complete spatial sums
before its full-spinor norm estimate. It retains the whole cofactor
polynomial through singular charts. After the exact joint center
pairing and all four signed electric–magnetic products, it proves

\[
\left|\frac{P(m)}{[Z_N(m)c_2(m)]^2}\right|
\le
2304N^9(8+|m|)^{12N^4-2}
e^{(4400N-13600)N^3}
(4\log N)^{128(N-3)N^3}
\bigl(1-N^{-192N^3}\bigr).
\]

This uses the inherited lower bound for the same original current,
with the entire intervening fermion density and both arcs:

\[
Z_Nc_2\ge
\frac{e^{-(2200N-6800)N^3}}
{N^3(4\log N)^{64(N-3)N^3}}.
\]

At N=36, m=0, the explicit enclosure is

\[
\left|\frac{P(0)}{[Z_{36}(0)c_2(12;0)]^2}\right|
\le
2304\,36^9\,8^{20155390}
e^{6755788800}(4\log36)^{197074944}
\bigl(1-36^{-8957952}\bigr).
\]

The inequality is valid for the full interacting integral. Its right
side exceeds one and grows without bound along admitted N, so it
supplies no useful anchor precision and no small-ratio conclusion.
No complete numerical Pfaffian center or remaining adjoint Haar mean
has been evaluated. The exact signed formula identifies that missing
integral before any absolute estimate; the finite receipt verifies
the coherent constants, center weights and polynomial algebra only.

## Original acceptance, transport and uniformity

The [anchor-first scope](signed/complete_anchored_mass_scope.md) keeps
the complete two-mass Pfaffian-density and resolvent difference,
all scalar/source/Wilson/cubic contacts and the difference of the
actual denominators. A sufficiently narrow anchor interval, including
one that crosses zero, could support a signed transport. No signed
transport has been established from this packet's broad interval.
The inherited transport identity is not counted again as a new group
or used to infer endpoint signs.

The exact reflection audit and the displayed enclosing inequality
extend to every admitted N with their stated parity qualifications.
A useful extension would additionally have to control the remaining
signed source pairing at the actual \((Z_Nc_2)^2\) scale, and establish
the required determinant exclusion at the same numerator zeros.
The gamma-zero-weighted history gap-square mismatch is retained; the
unweighted numerator-zero relation does not cancel it.

The original alternatives remain an actual same-mass numerator bracket
with determinant exclusion on its possible-zero set, or admissible
masses with \(\widehat\delta_N\ne0\) and

\[
N\,\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\longrightarrow0.
\]

Neither alternative is proved. No additional uniqueness, spectral-gap,
monotonicity, fixed-endpoint or stronger rate condition is imposed.
All original criteria, the direct Ward lane and the ledger are unchanged.

## Review and reproducibility

There is one new joined enclosing method and no diagnostic group.
Reusing the original reflection, denominator and transport identities
earns no additional method group or completion credit. Separately
attributed internal AI reviews bind the exact proof artifacts and
disclose reviewer contributions. They are not external human refereeing
or proof-assistant certification.

From the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_anchor_20261130/verify_packet.py --replay
python -I -B docs/maintenance/research_index.py --check
```

The packet gate is read-only. The original source paths and canonical
acceptance are frozen; the generated global index is checked separately
on the full tree. Publication appends the scientific discussion and
regenerates that index, preserving every other inherited leaf. See
[the work packet](WORK_PACKET.md), [scope acceptance](acceptance/acceptance_review.md)
and [canonical audit](acceptance/canonical_input_audit.json).
