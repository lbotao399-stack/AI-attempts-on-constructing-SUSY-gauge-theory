# Independent #1381 measured frame and frozen H1.A2 scope review

28 December 2026 UTC. Reviewer /root/944_ward_math. Directly read immutable PR #1381 head 96ff642ad7a885b2de7fb1c3084df30dc182d3c2 and the unchanged diagnostic H1 rubric. Source-level ACCEPT for the measured spin-frame / current-profile / full continuum conditional theorem, but **H1.A2 remains HOLD 3/4** on the stricter frozen criterion until the actual common source registration of its measurement hypotheses. No official or U1 score. This supplements, not replaces, the distinct prior official #1358 conditional theorem.

## Exact source pins

All under n1/research/mass_gap_h1_native_point_transfer_20261228 in the stated commit; directly checked Git blob IDs:
- MeasuredFrame.lean 33dca01d50fa0093175086bbadacf6f7e75bda40
- CurrentProfile.lean caddc1d620e2544ed4af4b12b661baa58ab59d6d
- MeasuredContinuumGap.lean 1d28ea0f2ea574c26f9611666fca09b17f0e8b6c
- ContinuumCurrentGap.lean c853aec4a4838454b1e9df201db85ada539ce980
- FrameUniqueness.lean 64d56d54e8abc4faf7dec0064f39660ce14ffebc
- MeasuredQuartic.lean ff546d3e4badb330036f56d9f7bce67880c0028d
- CurrentNormalization.lean 15d4aa457692c1d84faf858af853a0e849589164
- SlotMeasurements.lean 9934407f51b77d4515e0b105ef7f033354a5489b

No independent full Lean replay in this source receipt. Root separately verifies exact immutable source and published replay lock.

## Measured frame and actual current scope

MeasuredFrame.frameReadings C B K is exactly (1) physical label parity, (2) B.chargeLaw, (3) readBasis C B K and (4) threeTransforms C B. Together with slotDetection C and pointLabels C, measuredFrame builds a dependent SpinFrameData consisting of actual PointLorentz, PointParity and SpecialTensor with TensorLaw on the SAME chart C. The basis diagonal and three-iff-laws provide the actual spin transformation and exceptional tensor representation, with the fixed parity from physical labels, not a separate chosen basis on each cut. MeasuredQuartic proves anchor at the actual F.Bstar and genuine evenness/covariance; FrameUniqueness gives frame_unique, frame_iff and reconstruct_frame, so every such frame returns the same readings and there is no frame choice ambiguity. This is an actual finite source/measurement equivalence; it does not assert those physical readings are already provided. SlotDetection is a separating same-test hypothesis, with detect_of_real_tests deriving it only when original realTests/allTests are available. The pointLabels/coverage is a common chart statement, not automatic exhaustivity of arbitrary source vectors.

CurrentNormalization identifies native_current on the original compact fzStress with true stressForm (same chart label sums), proves normalized_conservation and fz-evenness. CurrentProfile.current_profile compares the fixed smooth time window with the original continuum profile only after insertion into the actual compact commutator at sufficiently large r. The support and fixedTime normalization are correct: r≥1, actual hookWall equal one inside radius 2r and zero outside radius 3r, exact same rescaled profile. No equality of arbitrary unbounded sharp windows is presumed. translation_of_words uses actual weakNormalization(C,κ) through weak_ordinary and ordinary_fixed, then exact eventual profile comparison along natural scales; current_limit_iff conversely recovers weakNormalization from original translationLimit by choosing r beyond the fixed compact support and requested bound, then exact charge. Thus normalized original FZ tensor generating translations is bound to the same physical chart if its genuine weak current measurement is supplied. This does not infer κ or its physical Ward value merely from a Lorentz transformation.

MeasuredContinuumGap.gap_from_measured_continuum applies gap_from_continuum_currents to the exact dependent measuredFrame, with the genuine same-sector Z,F,C, det, cover, frameReadings, nonzero κ and weakNormalization, TensorWard, realTests, SeparatedTests, ExteriorTurns and testSpaces, same collision/polynomial/spacelike data, WilsonIdentity, CollisionList and SurfaceRemainders. It retains every one of those premises. ContinuumCurrentGap derives cap, circles, original Ward span via point coverage, same current stress and final common vacuum/joint-spectrum threshold. This is valid conditional continuum theorem scope. It is not physical source supplier for the missing measured inputs.

## Frozen A2 verdict and actual remaining binding

A2 asks to bind P,Q,bar Q, grading, normalized FZ tensor phase and physical generator to the same H1 abstract sector/common domain; the closing residual is all charge/stress/translated counterparts in one normalized chart. The new measured-frame and current-profile results make real progress: uniqueness and translationLimit-equivalence are now exact on one measured chart, not merely separate identities. But the A2 frozen full connector cannot be scored by treating the four components of frameReadings (especially actual B.chargeLaw, readBasis, threeTransforms) and slotDetection/pointLabels as already true of the original common physical field without their actual original source identification. Likewise weakNormalization on the original κ must be an actual original translated stress/charge reading, not selected by equivalence alone. If these were explicitly part of the named A1 premise in their exact complete same-chart scope, the #1381 conditional connector would be available; the frozen A1/A2 rubric does not independently establish that binding. In particular the actual original Algebra(17),(18) full opposite-polarized trace/phase and common stress Ward are genuine source work, and the existing score may not be upgraded by moving those checks into a new premise. Therefore **HOLD A2 3/4** under unchanged strict rubric, without diminishing the exact new source result. No other criterion is graded here.

Signed /root/944_ward_math.
