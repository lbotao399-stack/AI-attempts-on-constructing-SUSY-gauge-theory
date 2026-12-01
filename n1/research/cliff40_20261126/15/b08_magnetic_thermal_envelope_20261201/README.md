# Complete magnetic thermal envelope and original determinant exclusions

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
ChatGPT, GPT-6 Astra Pro; substantive authors and distinct internal AI
reviewers are recorded in WORK_PACKET.md. Issue149, cliff40-15, PR239.

**Result:** a new nonlinear upper bound at the actual magnetic
selfcorrelation scale, a strictly improved all-cutoff magnetic derivative
bound, and stronger conditions excluding a common numerator/determinant
zero in the original physical law. Both complete histories and all
source outputs remain.

**Accepted score remains 40.48. The requested 40.60 is not established.**
The published [40.48 assessment][assessment] accepts the earlier positive
endpoint. This new packet earns zero further completion credit. Original
B08.3.3 and B08.3.5 remain incomplete; the research branch's frozen ledger
is not edited.

## New physical calculation

For \(3\mid N\), \(N\ge36\), \(t=N/3\), \(|m|\le1/2592\), and the
original \(g_N^2=1/\log N\),
\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{93}{5(1+m)N}.
\]
The sharper [thermal envelope](complete_magnetic_thermal_envelope.md)
retains the actual value of \(\langle\chi^B,\chi^B\rangle_t\).
Its proof uses a strictly concave positive integral and gives exact
rational tangent certificates. The full independent two-history version
uses the original \(N^6Z_N^2\) normalization and all sixteen output pairs.

The [paired bound](complete_paired_magnetic_bound.md) retains both
thermal orientations and both canonical row weights. Its uniform
constant is proved by a complete rational Bernstein certificate and
independently checked by a different Sturm calculation.

On every actual zero of the original numerator, the [determinant
calculation](determinant_thermal_envelope_consequence.md) gives explicit
lower margins. In particular every common zero must satisfy
\[
\begin{aligned}
\left[2\left(
-\partial_0^c\langle\chi^E,\chi^E\rangle_t
-\partial_0^cc_2(t)\right)\right]^t
&<\frac{24}{1+m}
[\langle\chi^B,\chi^B\rangle_t]^{t-1},\\
\langle\chi^B,\chi^B\rangle_t
+2t\left(
-\partial_0^c\langle\chi^E,\chi^E\rangle_t
-\partial_0^cc_2(t)\right)
&<\frac{24}{1+m}.
\end{aligned}
\]
Reversing either inequality, including equality, at an actual numerator
zero proves a strictly positive original determinant. No actual mass
has yet been shown to meet these sufficient comparisons.

## The finite-prefix sign obstruction

The [period36 note](period36_lower_side_and_small_coupling_obstruction.md)
independently evaluates all 46,656 original spatial momentum labels,
the complete compact harmonic term, all six rows and both thermal
images. At the lower side in the fixed-period weak-coupling limit,
\[
\frac{11953691203986458236592564421670}{10^{35}}
<
\mathfrak m_{36,0}(-1/2592)
<
\frac{11953691203986458236592564421671}{10^{35}}.
\]
The complete reference numerator and determinant are each positive.
The uniform fixed-period source theorem then makes the actual numerator
positive throughout the original cap for all sufficiently small positive
fixed running constants. This excludes a proof by merely reducing
that constant while retaining the family beginning at36.

The weak-coupling neighborhood is unquantified. It does not decide
the original constant one, and does not disprove the asymptotic
controlled-residual condition. This independent replay and consequence
of inherited mathematics receive no new primary-method or score credit.

## Reproduction and scope

Run from the repository root, with the PR207 checkout pinned exactly
as in input_provenance.json:

~~~sh
python3 -I -B n1/research/cliff40_20261126/15/b08_magnetic_thermal_envelope_20261201/verify_packet.py --external-input-root /path/to/pr207-inputs
~~~

The two new primary programs contain \(2+2=4\) exact scientific groups.
The separate period36 replay and independent Sturm verifier add no
primary groups. The frozen gate checks every new packet file and the
declared original source blobs, then requires byte-identical receipts.
The complete full repository checkout also checks the generated index.

These finite verifiers check their stated exact algebra and intervals.
The analytic proofs supply their uniform statements; no full interacting
physical Haar integral, actual tuned mass, Lean proof, external human
referee or continuum construction is claimed.

The next missing calculation is still the signed original numerator at
the declared coupling and an actual admissible original mass or sequence:
\[
|m_N|\le1/2592,\qquad \widehat\delta_N(m_N)\ne0,\qquad
N|P_N(m_N)/\widehat\delta_N(m_N)|\longrightarrow0.
\]

[assessment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6628e24b45b30b59b79c3093d7aa6bb2efc15138/n1/milestones/assessment.json
