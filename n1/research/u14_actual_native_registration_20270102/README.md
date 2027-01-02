# U14: separate fixed magnetic kernel completion from actual stationary registration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, U1.U14. Human operator
Li Botao. OpenAI ChatGPT agent, narrow source review dated 2 January 2027.
Input main `4f81ae0ced2cf22a35c1ceaa833076ac3ac25b2f`.
No new score, formal replay of the whole historical package, or
distinct-family acceptance is claimed by this note.

## The exact auxiliary kernel residual is already proved

The live [U14 ledger](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4f81ae0ced2cf22a35c1ceaa833076ac3ac25b2f/n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md)
still records grade 3/4 and lists both the actual
stationary/ConnectedRows registration and formal primary
weak-to-smooth kernel identification as remaining. The latter wording
does not describe the latest merged evidence.

* [GridChoice](../overlap_adjoint_20261205/MagneticGrid/GridChoice.lean),
  blob `3acf91a53f8868f243f22cf086c08ef8b84988c5`, proves
  `choice_exists : Nonempty Selection`. The actual reference
  parameters are obtained from `uniform_link_price`,
  `uniform_price`, `shift_possible` and `controlled_profiles`.
  This proof does **not** supply an original interacting history.
* [PatchChoice](../overlap_adjoint_20261205/NativeGrid/PatchChoice.lean),
  blob `35e70df3ba55d97561137862ca57f5e6771d4d63`, proves
  `patch_choice : Nonempty PatchChoice` and fixes the magnetic reference,
  the loop bound in the admissible link ball, the frequency and positive
  normalization constant before any stationary price is chosen.
* [Magnetic kernel](../mass_gap_u14_magnetic_dirac_regularity_20261229/Conclusion.lean#L56),
  blob `749c5c407d66ca86e4ec2eaeba55f092db1c6f91`, proves for every such
  `Selection` that the classical and weak kernels both have complex
  dimension four, that the closed kernel equals the common
  `continuumSpace`, and that each vector in that space has a unique
  actual smooth twisted harmonic representative on the cover with
  its a.e. cell restriction. It also proves the closed reduced
  bound and punctured-resolvent estimate.
* This is not solely an abstract existence proof: the
  [regularity derivation](../mass_gap_u14_magnetic_dirac_regularity_20261229/analysis.md)
  tests the actual twisted field with periodic scalar Fourier modes
  times twisted smooth tests, uses the actual Clifford cancellation,
  and reconstructs a smooth cover section using local twisted bump
  frames. It explicitly avoids intersecting uncountably many a.e.
  events, using finite frames and one additional test at a time.
* The existing [cross-family review](../mass_gap_u14_kernel_cross_review_20261229/REVIEW.md)
  blob `73ac67bf1e2823b633d912c993535047608d2b4c` (Anthropic Claude Opus
  5.6 reviewing GPT-6) independently accepts #1491 at exact
  `77bf96e6c42484dbd306731409c9aebd5c081540` and its instantiated
  auxiliary scope. The second proof's current files match the
  reviewed blob hashes: `KernelIdentification.lean`
  `58fadbe9c9421a8213f56cbf8d8e13cb31544d62`,
  `StatementCheck.lean` `cd4edf5134c59c00f9f333e9e48a1551c76c1ea8`,
  and `SmoothKernel.lean` `94270329c200f1268d175d3d4bc3be198bdf3b54`.
  The [peer scope record](../mass_gap_u14_kernel_cross_review_20261229/PEER_SCOPE.md),
  current blob `f454262e75b74ea2a6d498882d145768f0bcdb1b`, also records
  the targeted strict independent replay of five new files with
  12 standard-axiom reports. It does not claim independent recompilation
  of the entire dependency closure.
* The separate regularity package [replay](../mass_gap_u14_magnetic_dirac_regularity_20261229/replay.md)
  blob `aa9440121e57c4f4dcd1e0e34bdc8726d7a7f474` records author original
  and focused Lean 4.19 builds of 1,833 modules, 9,919 reports, 140 local
  modules and 798 local reports. The local source, local report and
  public log hashes are identical between modes. The reported allowed
  axioms are only propext, Classical.choice and Quot.sound. The current
  source inspection is not a fresh replay of those old builds.

Thus the **fixed auxiliary magnetic weak-to-smooth identification**
is already covered by an inhabited theorem on the intended reference,
with independent scientific review. It is not a mass-gap result for
the interacting theory.

## The actual same-history requirement is distinct and remains open

Read `magnetic_read` in the same Conclusion file, not merely
`magnetic_kernel`. It has explicit arguments

- a fixed `PatchChoice p`;
- an `OriginalHistory r` with the original history price;
- a valid actual history `z` satisfying `r.valid z`;
- `NativeRows n Λ (r.terminalCost z) r.a (C n⁻²) 1`;
- the occupied raw graph J-reality statement
  `jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw)`.

[HistoryBand](../mass_gap_u14_magnetic_dirac_regularity_20261229/HistoryBand.lean)
uses these arguments to obtain the spin-averaged Stationary matrix,
then prove its graph equals the original raw graph. It does not create
the actual history or the raw generated rows. [HistoryRead](../mass_gap_u14_magnetic_dirac_regularity_20261229/HistoryRead.lean)
similarly uses an explicit `generated` witness; it separates both
families once the actual rows and validity are given, rather than
producing the complete interacting family. The theorem's uniform
consequent is substantive but has these upstream antecedents.

No valid U14 grade increase follows solely from the corrected residual
description: grade one requires the actual original stationary and
raw-row registration and the independent acceptance under the fixed
rubric. The proposed residual correction is to retain only the
actual U03/ConnectedRows and original generated-row/graph
registration, together with their application to the same selected
magnetic history. No score file is changed here.

## Native pointwise-to-coefficient reality connector

There is a smaller exact registration problem that can be separated
from obtaining the uniform bounds. The occupied compression in
[the determinant derivation](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md)
and [its curved form](../overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md)
uses a real spin-blind link block S, the fine and coarse occupied
projectors P and H and the incoming particle-hole graph B = 1 + C.
On an admissible real-link curve, write the full domain projector as
Pi = P ⊕ (1-H), R = (A_F B, A_G), Z = R Pi R†, and E for extraction
of the empty coarse slot. The outgoing occupied graph is exactly

    Y = -E Pi R† Z⁻¹ A_G H.

Use the native equality A J_source = J_target conjugate(A) (the
J matrices on their respective registers are skew under transpose).
Real adjoint transport and real winding signs imply that S and the
spin-blind inclusions intertwine these real structures. The existing
[NativeReality proof](../overlap_adjoint_20261205/NativeGrid/NativeReality.lean) gives the equality for the occupied projection.
The full direct sum has the corresponding block-diagonal J.
Products and adjoints are intertwiners, and a two-sided inverse of a
square intertwiner is an intertwiner. Therefore, if the incoming raw
graph is J-real, Y is J-real on every real-coordinate point on which
the displayed inverse exists. The zero incoming graph is real, giving
a pointwise finite-history induction; subtraction of a transported
J-real graph preserves the equality. This conclusion is prior to spin
averaging and does not assume graph reality by replacing output with
its averaged graph.

For a literal real-coordinate curve F(t) in that actual output,
suppose the coefficient registration is the actual two-sided limit

    c1 = lim_{t→0} (F(t)-c0)/t,
    c2 = lim_{t→0} (F(t)-c0-t c1)/t².

The J-real matrices are a closed real vector subspace. Thus if
F(t) is J-real on a punctured neighborhood and c0 is J-real, the
two coefficients are J-real, including the second coefficient after
subtraction of the registered first. No complex direction derivative
claim is needed. The algebraic compression and this coefficient
transfer are implemented in RealJets.lean. This complements the [native-band registration](../mass_gap_u03_actual_complete_intrinsic_native_history_dec29/ActualStationaryCompleteNativeBand948.lean) and the [generated-jet reality](../mass_gap_u03_actual_native_rows_sampled_band_dec29/ActualStationaryJetReality948.lean) proofs, replacing independent
jet-reality assumptions by literal generation and its coefficient
limits. It is not a replacement for the coefficient-limit proof itself.

In particular, the physical use of this statement still requires
identifying the registered native rows with coefficients of exactly
that generated output and its lower-history transport. If the raw
registered row includes additional components, only its occupied
graph projection needs to satisfy J-reality; one may not silently
identify all raw rows with the output. For signed integrals, a
pointwise real structure passes to real scalar weighted sums and
their convergent limits; complex insertion weights need a separate
argument. Likewise, the real curves must stay in the admitted
physical real-link domain, and the same selected history and its
terminal NativeRows must exist. This note neither supplies those
antecedents nor asserts the resulting U14 magnetic read for an
unrelated or purely auxiliary history.

### Implement the original symmetry averaging at the raw label level

There is a second, source-specific way to bind the preceding fact to
the actual row roster, without incurring a new rooted coefficient
price. Original [Stationary §2](../overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md)
explicitly permits averaging the constructed numerical rows under
spin reality; §5 uses those same periodic numerical rows with
physical seam signs. The native spin transform has exact entries
(see [GraphReality](../mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryGraphReality948.lean))

    T(G)_{ij} = s_i conjugate(G_{i'j'}) s_j,

where i' reverses only spin, leaving the physical site and color
unchanged, and s_i = ±1; these are the literal jRev and jSign of
[PhysicalSignJ](../mass_gap_native_actual_physical_spectral_band_20261228/ActualNativePhysicalSignJ.lean). Thus i ↦ i' is a site-preserving involution
and s_{i'} = -s_i. The full transform is an involution, not a
conjugate transpose which would interchange physical sources.

Given literal registered generated [NativeRows](../mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryCountableNative948.lean),
write its pretransport coefficient z(i,j,l), evaluated RowTerm
coefficient b(i,j,l), first factor q, optional second factor r,
radius R and winding flag w. To implement the prescribed numerical
averaging, duplicate the existing labels by a two-element tag;
do not change the physical link field or the stationary history.
For branch 0 use (z/2, b/2, q, r, R, w) at (i,j,l).
For branch 1 reverse only spin indices, take the original entry
at (i',j',l), and use

    (s_i conjugate(z) s_j/2, s_i conjugate(b) s_j/2,
     conjugate(q), optionMap(conjugate,r), R, w).

These are literal original labels with the spin conjugation
and scalar numerical factor attached. Conjugating both curvature
read factors is essential; merely conjugating the coefficient is
not valid for complex evaluated factors. The physical SU(2)
adjoint paths are real, and the winding seam sign is real,
so no new paths or altered winding flags are introduced.
In the original unaveraged bound the row radius depends on the
physical sites, and therefore is unchanged by reversing spin.

Each tagged term satisfies the original geometry, magnitude,
curvature and winding tests: absolute values of conjugates are
unchanged, and the comparison of b to z is multiplied by one half
on both sides. Its rooted cost is **exactly** half the respective
original cost. Absolute summability on the duplicated label type
follows by splitting the two summable branches. The total summed
cost of row i is half the old row-i cost plus half the old
row-i' cost because summation over j is permuted by j↦j'; the
same argument gives the column cap. Consequently this explicit
roster has the same A, a, ε and B parameters, including the true
terminal history price A, not a larger ad hoc cap. Its literal
evaluated raw sum is (G+T(G))/2 by absolute convergence and
the exact factor formula. T² = id implies this raw sum is
spin-real. This argument is a source-level row representation
and cost calculation; no new formal NativeRows constructor is
claimed.

On the same admitted history, if the original projected graph is
Y = (1-H) G H, the earlier compression argument supplies its
reality from literal generated coefficients and the real-coordinate
lower transport. The merged GraphReality.average_graph theorem
then identifies the projected spin-average with exactly Y.
Alternatively, when the original registered labels already include
the explicitly prescribed symmetry average, this concrete label
construction accounts for the averaging in the registration rather
than imposing it after evaluation. Neither route licenses averaging
an unrelated graph and calling it the physical one. The remaining
hard input is the construction of the admitted actual generated
history with its registered NativeRows and exact physical graph
read, as above. In particular the typed COp Registration and actual
terminal F1/F2 coefficient roster are not produced merely by this
numerical transformation. This algebra does not manufacture that history.

### Status of upstream supply

The [ActualHistory constructor](../mass_gap_u03_actual_complete_intrinsic_native_history_dec29/ActualStationaryCompleteHistoryCtor948.lean)
still has literal all-depth `RosterUpdate` fields `step1` and `step2`
with q1,q2≤1/2. The [terminal packet](../mass_gap_u03_actual_complete_intrinsic_native_history_dec29/ActualStationaryCompleteTerminalPacket948.lean)
then requires the actual terminal F1,F2 typed registrations, transport
bounds and summability of the same physical degree-one and degree-two
families. Its `actual_read` gives the sum of those two reads and
`NativeInput.rows` flattens the terminal price once. The row-label
argument above is compatible with that price and with the projected
same-history equality, but does not prove either all-depth update
or actual typed terminal generation. Thus no new inhabitation of
`NativeInput` on the interacting selected history has been supplied.
In particular one cannot exploit a vacuous valid-history predicate or
the independent zero stationary graph to invoke the conditional U14
consequent as though it held on the actual trajectory.
