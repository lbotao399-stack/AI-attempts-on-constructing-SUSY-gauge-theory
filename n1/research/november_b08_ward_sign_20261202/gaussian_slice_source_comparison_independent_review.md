# Independent review: complete Gaussian-slice differentiated-source obstruction

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, agent /root/negative_bridge.
Author: the same AI system in the separate /root/signed_source lane;
transfer-architecture proposal: /root.

**Decision: accept the complete auxiliary counterexample at its stated
scope.** A positive Gaussian slice, its own positive scalar convolution,
the entire Fock space, all elementary CAR rows, and the same positive
thermal partition do not imply a period-uniform comparison of every
differentiated-density source with those elementary rows. The proof does
not assert that this example is the Wilson theory or refute the original
Wilson current comparison. No scientific score changes.

## 1. Independent reconstruction of the complete architecture

I read the entire proof and author verifier, independently fetched the
four pinned source files, and constructed separate exact matrices for all
eight occupation states and both bosonic values. My implementation uses
SymPy rational/radical matrices; the author's implementation independently
uses fractions and a two-component exact quadratic field.

The coherent source relation is imported correctly. In canonical
normalization the full source coefficient is \(c_iF_b\), not a product
of independently normalized one-field maps. The scalar complete density
\(F_b=b^{3-n}\) and the fixed two normalizing halves give
\(b^{-1/2}c_i\) and its adjoint. For the actual even pairing
\(c_2c_3\), I obtain directly

\[
F_b^{-1/2}
\left.\frac{d}{ds}(c_1F_{b,s})\right|_{s=0}
F_b^{-1/2}
=b^{-3/2}
\left(-c_1c_2c_3+c_1c_2^\dagger c_3^\dagger\right).
\]

The two signs are correct in the increasing-creation occupation basis:
the two transitions are \(|0\rangle\langle123|\) and
\(|23\rangle\langle1|\). Both are retained. The derivative is a genuine
mark of the Gaussian density that defines the base transfer.

The distinction between the two normalization operations is essential
and is now explicit. Differentiating the base-normalized raw density
mark gives the displayed cubic operator. Differentiating the moving
normalized elementary field also differentiates its two density halves;
in this particular factorized example that derivative vanishes.
The proof does not interchange them.

For the specified \(v\), \(B\), and \(K\), I obtain the same four
occupation blocks, each with determinant \(1/128\), trace as stated,
and off-diagonal entry \(1/32\). The complete matrix is strictly
positive because \(K\) is strictly positive and both density halves
are invertible. All sixteen states, including both parity sectors,
remain.

## 2. Exact spectral and thermal calculation

The complete top eigenvalue is
\((195+\sqrt{35977})/512\), with exactly the two indicated copies.
The remaining eigenvalues are strictly positive and at most \(7/32\).
The other two block eigenvalues are
\((15\pm\sqrt{97})/128\). The normalized complement bound \(7/24\)
is therefore valid.

I constructed the full top spectral projector directly as a polynomial
in the two top occupation blocks. The independent matrix calculation
gives

\[
P\widehat\psi_iP=P\widehat{\bar\psi_i}P=0
\]

for all six complete elementary rows. The marked source and its
adjoint instead have complete top squared weight

\[
\operatorname{Tr}(PR^\dagger PR+PRPR^\dagger)
=\frac{8450}{35977}.
\]

The full elementary Hilbert–Schmidt squared sum is \(102\).
Its four top/complement contributions are exactly

\[
0,\qquad \frac{51}{4},\qquad \frac{51}{4},
\qquad \frac{153}{2}.
\]

These identities verify the stronger two-arc inequality in the proof,
rather than only a bound on one selected source. On every period
\(3\mid N\), \(N\ge36\), with \(t=N/3\), its ratio floor is exactly

\[
\frac{8450}{35977\cdot102}
\left(\frac{24}{7}\right)^{N/3}
=
\frac{4225}{1834827}
\left(\frac{24}{7}\right)^{N/3}.
\]

The all-period conclusion follows from the displayed spectral
inequality. It is not inferred from the three finite periods used in
the author's direct trace replay. The complete partition is
\(2\operatorname{Tr}T_0^N+6\operatorname{Tr}T_1^N\); dividing both
readings by this same strictly positive trace leaves the ratio intact.

The final bounded-bosonic-coefficient extension is also correct.
Every elementary linear CAR row still changes occupation by one, so
its top-to-top block vanishes even if its bosonic operator coefficient
is arbitrary. A fixed finite collection merely changes the finite
total Hilbert–Schmidt squared budget. This argument does not identify
the original electric current, with its differentiated density, with
that linear frame.

## 3. Source audit

I independently fetched each full file at its immutable commit and
checked the cached Git blob against the connector result:

| Source | Git blob | Independently checked role |
|---|---|---|
| Complete graded source theorem, 74550a0e38db543b07de0ee34fc4efd85aec0222 | 75324f1cb1179284b54652d2eb2dc8f16e2087a5 | Exact odd source order, full coefficient map, coincident contacts and frozen-half map |
| Canonical negative-mass transfer note, 9942eea8a4cdf52620a997b54ae41ccb4e47ddd1 | 5505e61ed4326ebadd3e537e5408bbbfdee324da | Complete positive Gaussian density and the \(MKM\) transfer architecture |
| Negative-mass source-plane theorem, 175d1825003cf957dd692fd52cec038b13e402d8 | 2a8f3caa952f006a14ecb0e413dc485b4f856846 | Original ordered differentiated electric source and the remaining current-relative gap |
| November QCD Calibration.lean, 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7 | 8302b0a7d1e41c3c48877bc86c54815501490b69 | Actual marked/unmarked profile calibration and marked-density transport definitions |

The proof uses the November calibration as a definition to be
transferred, not as an established Majorana normalization theorem.
The original source theorem provides absolute local operator and
thermal-trace bounds; those bounds are not contradicted. The example
exposes the additional, unsupported implication from them to a
long-arc relative source comparison.

## 4. Commands actually run and results

From the directory containing the frozen files:

    python3 -I -B independent_gaussian_cubic_review.py
    python3 -I -B verify_gaussian_slice_source_comparison.py --source-cache inputs

The first command passed **87 exact assertions**, independently
reconstructing the full matrices, complete marked derivative, all six
linear source rows, both top states, projector weights and partition
multiplicities.

The second command passed **191 exact assertions** and checked all
four immutable source blobs. Its complete JSON output is identical
to the author's recorded receipt. I also inspected its implementation,
including the exact quadratic-field projector, both cubic terms,
the omitted-term negative control, all-state direct thermal traces,
occupation-block comparison and the identical normalization test.

No floating-point assertion, physical gauge-field quadrature,
continuum claim, Lean build or external human review is involved.

## 5. Frozen artifact bindings

| Artifact | SHA-256 |
|---|---|
| gaussian_slice_source_comparison_obstruction.md | 1aa12c83f0af1d20365c56ba8a7aba8e881211ebd3d6cfb3fed60fd9adfd7f92 |
| verify_gaussian_slice_source_comparison.py | f0a3df935b9eb288110469f4c146672a5488314a77757a9d3e0791a1e89283e4 |
| gaussian_slice_source_comparison_sources.json | 94acbb521b88d336ed6bf1ec2ff07addab74d6835d4b31f4f703252882c02b5d |
| gaussian_slice_source_comparison_receipt.json | 790da15c34c51975d8f153ce43018dd2b638cb97f8dd42b5cc924dd344927d76 |
| independent_author_gaussian_slice_replay.json | 790da15c34c51975d8f153ce43018dd2b638cb97f8dd42b5cc924dd344927d76 |
| independent_gaussian_cubic_review.py | 2b2fd030d1894331f90b5c48f4504160b8b4c45f7b4d48e5e659f216296ecb1f |
| independent_gaussian_cubic_review_receipt.json | 13d8ce8e5b0f4212eec9b1ef2dcf3625e2f2c25951a1b8dcdb34522c90b88526 |

The optional source-cache names in the manifest are inputs to the
declared --source-cache command, not unpublished scientific premises.
The four sources remain independently retrievable from their immutable
repository paths.

## 6. Acceptance boundary and attribution

This is a complete counterexample to the stated generic implication
using the same Gaussian density for the transfer and marked source.
It is not a counterexample to a theorem using additional Wilson
geometry, Gauss projection, current-specific cancellations or
spectral information. The original \(P_N(-1/2,4\log N)\), physical
source comparison and score-bearing B08/C14/C18 claims remain open.
The score remains \(1012/25=40.48\).

The reviewer independently reconstructed the algebra and computations.
During review I requested the explicit frozen-half versus moving-half
distinction and noted the extension to bounded bosonic coefficients;
neither changes the author's complete auxiliary model or its core
counterexample. This is separately attributed internal AI review.

