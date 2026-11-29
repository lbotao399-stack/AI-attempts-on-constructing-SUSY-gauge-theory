# Independent analytic review: complete temporal reconstruction

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/block_acceptance_33`; distinct from the temporal proof's authors. This is an internal AI review, not external human refereeing or formal verification.

## Frozen material and replay

Input commit `066aca08ef3b653ea76d64cfd999979e05a1c9ae`, input tree `28cc97804f53363e8c81a2e6c402207dab123afe`.

| Reviewed file | SHA-256 |
|---|---|
| [Temporal proof](../transfer/complete_temporal_source_reconstruction.md) | `f134dea2528edf38f6a771ca3d34fb34b10cf1dd92236189faebe9e193ec0f40` |
| [Exact verifier](../transfer/verify_temporal_reconstruction.py) | `6a596e7809b024ea61374c12529a3e9cbbb5d88da852f9fcc1837a0341a659f6` |
| [Author receipt](../transfer/temporal_reconstruction_checks.json) | `a931ecf136ad94de2b0168b9f74e9e6e8774404110fd1d542b217116ca63ef19` |

I read the complete proof and verifier, independently matched all seven supplier identities to my freshly fetched nontruncated input tree, and checked their local bytes. I independently reran `python3 -I -B transfer/verify_temporal_reconstruction.py`. All six exact method groups passed; stdout matches the frozen author receipt byte for byte. The independent output is saved in [transfer_independent_replay.json](transfer_independent_replay.json), with exact provenance in [transfer_reviewed_bytes.json](transfer_reviewed_bytes.json). Seven source-identity checks are separate from those six method groups.

## Analytic decision

**Accepted as a new exact relative source identity on its declared physical domain. No endpoint or mass-existence conclusion follows.**

I independently checked the following calculations and domains.

1. The Fourier kernel has integral \(1/3\). In the contour calculation the two residues give

\[
\frac{4\pi}{\sqrt3}(e^{-2E}-e^{-4E}),
\]

while the vertical shift gives \(1-e^{-6E}\). After the original change of variables the multiplier is exactly

\[
\frac{\sinh E}{\sinh(3E)}
=\frac1{3+4\sinh^2E}.
\]

Its continuous value at zero is \(1/3\). All zero-energy transitions remain included. The integral is a weak-operator integral for general bounded sources and a Bochner integral for Hilbert–Schmidt columns; no operator-norm continuity assumption is needed.

2. Relative to the original column in equation (2), the four-step and eight-step centered marks have multipliers \(\sinh E\) and \(\sinh(3E)\), respectively. The thermal powers in equation (8) are therefore exact. On \(t=N/3\ge12\), both eight-step arcs are nonnegative and the inherited bounded current plus trace-class transfer gives the required Hilbert–Schmidt domain. The whole transfer and every mark are carried by the same polar unitary when changing representations. Noncommutation and the complete physical trace consequently transport together.

3. The Fourier multiplier is strictly positive and at most \(1/3\). This proves positive selfadjointness on the complete weighted thermal operator space, and norm \(1/3\). It is stronger than merely observing that the scalar kernel is positive. The strict upper inequality for the original current imports the already proved physical noncommutation theorem. It gives no uniform positive rate for the deficit and earns no repeated strictness credit.

4. I checked the same-current moment refinement independently. The mean of \(\sinh^2E\) under the entire normalized thermal transition sum is

\[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}.
\]

Convexity of \(1/(3+4u)\) gives equation (10a), with denominator \(c_2(t-2)+c_2(t)+c_2(t+2)\). The pointwise deficit is at most \(4u/9\), giving equation (10b). These are actual same-current inequalities, without an auxiliary partition normalization. They do not evaluate those current moments or the signed Ward numerator.

5. Three-step composition and the nine-step kernel have the correct normalization and multiplier. A nine-step centered mark has width twenty, so the note correctly declines to use that mark at \(N=36\). The exact remainder powers in equation (15) keep all three possible original cut residues. No integer coarse separation \(N/9\) is assumed.

6. The sign example is an auxiliary complete finite system. It retains all 64 states of six canonical modes, four coherent source outputs, both thermal orientations, and the original unequal arcs. The multipliers \(4/21\) and \(16/273\) transform paired contributions \(1,-2\) into \(20/273>0\), whereas the unfiltered sum is \(-1\). I checked the full source adjoint, matrix construction, and exact replay. This refutes the generic inference that this positive map preserves every mixed pairing's sign. It does not provide a Wilson counterexample or a physical endpoint value.

7. The imported physical-strip Ward identity is used only after its complete interior integration. The point-split cubic term and coincident source contacts remain. I independently checked the signs in equation (19c): from \(s_i=-b_i-mc_i\),

\[
s_2\tau_1-s_1\tau_2
=m(c_1\tau_2-c_2\tau_1)+b_1\tau_2-b_2\tau_1,
\]

and from \(s_1=\partial_0^c c_2-2\tau_1\), \(s_2=\partial_0^c c_1-2\tau_2\),

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\]

The mass terms cancel in the second identity. The two mixed full-defect terms remain unoriented. The current's positive quadratic form supplies no bound for them by itself.

8. Fixed-mass reconstruction does not justify freezing the mass-dependent transfer, source, imaginary powers, or normalized gauge response. The proof explicitly preserves those dependences and claims no derivative bound from the contraction alone. The exact auxiliary derivative check detects the omitted filter derivative. PR 211 remains regularity input only.

## Scope and remaining obligation

The analytic identity holds on the actual prescribed \(\beta_N=4\log N\), original cut, and entire original mass cap. It retains the full physical fields and source polynomial. It is not an executed compact Wilson integral or an asymptotic tuning construction. The verifier's periods \(36,39,42,60\) are auxiliary algebraic checks only.

Products in the raw numerator and determinant keep their independent integrations; the squared residual keeps four. No signed central values, determinant exclusion at a candidate mass, strict regular residual, or all-cutoff tuned family are established. Therefore the reviewed score remains **40.44**, with **zero new completion credit**. The final acceptance decision is recorded separately and reuses the unchanged rubric.
