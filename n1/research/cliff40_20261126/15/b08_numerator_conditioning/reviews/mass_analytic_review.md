# Independent analytic review of the complete Ward numerator calculation

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/conditioning_research`. Author reviewed: ChatGPT, GPT-6 Astra Pro,
`/root/mass_domain_research`. Scientific input:
`30810e06fc34b9fec1fdde22d1fe6f96723cf292`.

**Decision: accept the stated bounded numerator and response-coefficient
theorems, conditional on their pinned accepted inputs.** This is a
separately attributed internal AI review. It is not external human
refereeing, formal verification, a new audit of every imported transfer
argument, or approval of additional scientific credit.

The reviewed proof is
[full_ward_numerator_calibration.md](../mass/full_ward_numerator_calibration.md),
SHA-256 `5a1ae0486b6a85c8a820f0b79307e6d11bfc9a8360bd40194cf8246e6b393aa7`.
The exact input bytes, complete checker output, executed command and
before/after byte comparison are in
[mass_analytic_review_snapshot.json](mass_analytic_review_snapshot.json).
No author file was edited by this reviewer.

## 1. Complete original current and readout identities

I compared the original current definition with equations (5)--(7) of
the new proof. For electric curvature, anticommuting the temporal
Clifford matrix through the spatial matrix gives
\(\gamma_0\gamma_i\gamma_0=-\gamma_i\); for magnetic curvature it
commutes through both spatial matrices. Therefore the full identity is
exactly

\[
 S_0=\gamma_0\chi-2T_0,\qquad T_0=\gamma_0\chi^E.
\]

Multiplication at the sink by \(\gamma_0\) interchanges the two original
readouts: the first contains \(C\), the second \(C\gamma_0\), and
\(\gamma_0^2=I\). Thus the two \(-2\tau_i\) terms cancel in the
original numerator. Substituting \(\chi=\chi^E+\chi^B\) cancels the
electric--electric product while keeping both mixed products in the
displayed order. This is an identity among complete integrated
amplitudes; it introduces no deletion of a term from an individual
current or probe.

The trace calculation also has the correct Majorana sign. The original
probe bivector has transpose
\((\gamma_\mu\gamma_\nu)^T=-C\gamma_\mu\gamma_\nu C^{-1}\).
After the original charge-conjugation factors cancel inside the trace,
the overall minus sign remains. For the actual shortest temporal hop,
\(\gamma_0(I+\gamma_0)/2=(I+\gamma_0)/2\), so the complete \(S_0\)
highest-coefficient trace equals the original \(\chi\) trace. The
electric diagonal entries are \((2,-2)\), the magnetic entries
\((2,2)\), and the \(T_0\) electric entries \((-2,2)\). All unequal
planes vanish. These statements retain all four spinor rows and every
clover leaf.

## 2. Separated degrees and the earlier time slice

The imported separated-degree argument applies to the full two-gluino
polynomial before gauge integration. The centered difference contributes
the earlier slice with coefficient \(-1/2\), at separation \(t-1\).
Its later slice has separation \(t+1\), reducing the maximal mass degree
by two. The opposite temporal orientation has length \(N-t+1\), so
it cannot contribute to this highest degree. Its thermal sign remains
in the lower coefficients.

The oriented vacuum Pfaffian has leading coefficient one, and no shorter
fermion walk connects the two separated sites. Consequently the first
two coefficients in equation (12) of the proof are

\[
 [m^{6N^4-t}]\widehat s_1=-E(t-1)-B(t-1),\qquad
 [m^{6N^4-t}]\widehat s_2=E(t-1)-B(t-1).
\]

The imported \(\widehat\tau_i\) coefficients are
\(E(t-1),-E(t-1)\). Their substitution yields exactly

\[
 [m^{12N^4-2t}]P
 =(E(t-1)-B(t-1))E(t-1)
 -(-E(t-1)-B(t-1))(-E(t-1))
 =-2B(t-1)E(t-1).
\]

Both products still mean products of independent complete integrals.
Using the same symbols for their equal integrated values does not
identify their integration histories.

## 3. Transfer constants and the response polynomial

I checked the imported full-transfer bounds at \(u=t-1\). Since
\(N\ge36\) and \(t=N/3\), this separation lies in the proved range
\(2\le u\le N/2\). The power of each marked norm is \(N-t\), and
the power of each inverse-moment denominator is \(N-t-1\).
The coefficient calculation is

\[
 \frac{2(3/4)^{N-t}[3/(169\beta^2)]^{N-t}}
 {4^{N-t-1}36^{N-t-1}}
 e^{-72\beta N^3(N-t)}
 =\frac{288e^{-48\beta N^4}}{(10816\beta^2)^{2N/3}}.
\]

Its sign is strictly positive. The numerator upper degree therefore
becomes its exact degree, \(12N^4-2t\). The original determinant has
degree one lower and highest coefficient \(-4B(t)E(t-1)\).
In the derivative numerator, the leading contributions have degree
\(24N^4-4t-2\); their difference is the product of the two leading
coefficients multiplied by their degree difference, exactly one.
Hence

\[
 [m^{24N^4-4t-2}]
 ((\partial_mP)\widehat\delta-P\partial_m\widehat\delta)
 =8B(t-1)B(t)E(t-1)^2,
\]

\[
 288\cdot3072=884736,
 \qquad
 8B(t-1)B(t)E(t-1)^2
 \ge\frac{884736e^{-96\beta N^4}}
 {(10816\beta^2)^{4N/3}}.
\]

The derivative calculation uses polynomials and the exact Berezin mass
insertion, so it requires no Dirac inverse on a kernel stratum. I asked
the author to restore the original qualification that this insertion
formula applies to observables with no explicit bare-mass dependence.
The author made that clarification. The current insertions used here
meet the qualification; the result and all constants are unchanged.

The defect coefficients also agree with
\(\widehat b_i=-\widehat s_i-m\widehat c_i\). Using this exact full
identity retains the cubic Ward defect and its four-gluino contribution;
it does not replace it by a two-gluino approximation.

## 4. Physical normalization and the claimed limitation

The numerator and determinant have two unnormalized histories each.
Their common physical normalization cancels exactly in
\(\mathfrak m=P/\widehat\delta\), while the absolute physical
determinant is \(\delta=\widehat\delta/Z_N^2\). Equation (22) of
the proof divides \(|P|\) by the original \(Z_N^2\), then applies
the accepted lower bound for \(|\delta|\). Its factor of \(N\),
its exponential, and every degree power are correct. It is accurately
labeled an imported-calibration corollary, with no new assertion that
its right-hand side tends to zero.

The highest numerator and response-numerator degrees are even. Their
positive highest coefficients yield neither a real zero nor a sign at
a prescribed finite mass. The displayed polynomial fixture preserves
the stated degree bounds, highest coefficients, and original Ward
algebra, yet its only numerator zero in the cap is also a determinant
zero and the quotient has a strictly positive removable limit. This
correctly refutes the proposed algebraic inference. It is explicitly
not presented as an interacting Wilson model or as a counterexample to
the physical existence problem.

The exact large-mass limits are rational-polynomial consequences and
are correctly separated from signed-cap claims. The proof does not
claim common-root exclusion, a physical critical mass, adequate
critical-domain conditioning, a compatible interacting trajectory, or
a uniform complete renormalized source estimate.

## 5. Verification and acceptance boundary

I ran the frozen verifier with Python's isolated and no-bytecode flags.
**All 36 declared exact finite checks passed.** The six source copies
passed byte-count, SHA-256, and Git-blob verification. The finite trace
calculation includes all 72 \(S_0\) entries, 72 \(\chi\) entries and
36 \(T_0\) entries, with all four spinor rows. These entries are not
being relabeled as additional declared tests. Author files were hashed
before and after the replay and remained unchanged.

Acceptance is limited to the two original polynomial coefficient
theorems and their exact stated corollaries. The accepted determinant
anchor and its complete transfer theorem remain imported premises.
The finite checker does not evaluate the original compact interacting
integral or establish its arbitrary-period transfer estimates.
Original B08 remains open; this analytic acceptance supplies no new
whole milestone closure.
