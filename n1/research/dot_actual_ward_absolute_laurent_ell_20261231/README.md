# Actual stationary Ward syzygy, absolute Laurent lift and ell physical contour source manifest

Exact UTF-8 bytes SHA256. This is ADDITIONAL to 14-source coupled C3/C4 manifest 5b657f5bc01c1429d928fc910348e430425313312b624f7d2065cf401bdb7d02, not a change of earlier pinned sources. Source-only candidate files (no new native pass or score). All proofs operate on true actual physical ordinary gauge source, not alternate free matrix or generic K.

1. ActualStationaryPhysicalWardUnit432.lean
   SHA 15455b9d879052f273c2c513c5385a913dfefdd93da6ad3efb199bb31b5a34b3; 3367 bytes; imports: ActualOrdinaryClassicalChildRecord432, Mathlib.LinearAlgebra.Multilinear.Basic.
2. ActualStationaryWardBasedFaceGauge432.lean
   SHA 3f801e5bd6920657786440f64ed8fa433e3c678c0e4e9fa29dec0df37f78410f; 3170 bytes; imports: ActualNonlinearSameRootTreeGauge432, ActualOrdinaryClassicalChildRecord432.
3. ActualWardIPauliInvariantTrace432.lean
   SHA 98ed34c2f8703e5f9877169ff440093a1bac17038b151dac213bd2949e7d30c6; 3549 bytes; imports: Paper.Step01, Mathlib.Tactic.NoncommRing, Mathlib.Tactic.FinCases.
4. ActualWardCurvatureSkewRead432.lean
   SHA 1592c0d2b227ba1a10d723d674559d4dc7c32e479e43d06f455f1ee016a3d5ef; 3849 bytes; imports: ActualWardIPauliInvariantTrace432, ActualStationaryWardBasedFaceGauge432.
5. ActualWardIPauliTensorContraction432.lean
   SHA d4c8839df16eb83af73196dea69de0dbfd6378008dc816c20c251dc3cdd26a25; 3509 bytes; imports: ActualWardIPauliInvariantTrace432, ActualOrdinaryClassicalChildRecord432, Mathlib.Algebra.BigOperators.Fin.
6. ActualStationaryLaurentDivisionAbsolute432.lean
   SHA 402b860fa45b7915d575bc46fd4b7d5fdbdbe3b3f8e1dfbd4e1fe6ba02cf94d2; 5522 bytes; imports: ActualStationaryLaurentDivisionRoster432, Mathlib.Topology.Algebra.InfiniteSum.Real, Mathlib.Data.Int.Order.Lemmas.
7. ActualStationaryLaurentDivisionGroupedAbsolute432.lean
   SHA 5f08f8fb711342f7bb93407730f3b061fc588f2697419b8698206ccaf0b5f1ad; 3997 bytes; imports: ActualStationaryLaurentDivisionAbsolute432, Mathlib.Analysis.Normed.Group.InfiniteSum.
8. ActualPhysicalLaurentExteriorLiftAbsolute432.lean
   SHA fba2ff67e15adb8bda044d823edd27fc8b9583daa236d86905023ccd548953c5; 3887 bytes; imports: ActualPhysicalLaurentExteriorLift432, ActualStationaryLaurentDivisionGroupedAbsolute432.
9. ActualPhysicalLaurentExteriorLiftGroupedAbsolute432.lean
   SHA 25fdab8271dea97a8d56655c060bfe100fbb20d61da557a267ca941229c82241; 4476 bytes; imports: ActualPhysicalLaurentExteriorLiftAbsolute432, Mathlib.Analysis.Normed.Group.InfiniteSum.
10. ActualOrdinaryEllCoverDecay432.lean
   SHA 93d2982b6014c5c43dba2af9e1cb5355332eab0aee73122d4df5e4349910c661; 3568 bytes; imports: ActualOrdinaryEllPhysicalFiniteLinearity432, Mathlib.Analysis.SpecificLimits.Normed, Mathlib.Topology.Algebra.InfiniteSum.Real, Mathlib.Data.Fin.VecNotation.
11. ActualOrdinaryEllFourierContourCap432.lean
   SHA 68c6ed5195196bed013db80cd517907bec2c7b103e2a7a4f169bee8e7b035dc9; 5593 bytes; imports: ActualOrdinaryEllCoverDecay432, Mathlib.MeasureTheory.Integral.Bochner.Set, Mathlib.MeasureTheory.Measure.Lebesgue.Basic.
12. ActualPeriodicFourierHorizontalShift432.lean
   SHA 4f75ec419ea037d2593aacd8f2f832ab882aa43006a46ebe6b52d241873daab3; 3350 bytes; imports: Mathlib.Analysis.Complex.CauchyIntegral, Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic, Mathlib.Tactic.Ring.
13. ActualPhysicalFourierBoxFubini432.lean
   SHA 9b842543458da48a2bfc9ada3229e2249d418a64ce43f8d8bec33289176761fc; 3563 bytes; imports: ActualOrdinaryEllFourierContourCap432, Mathlib.MeasureTheory.Integral.TorusIntegral.
14. ActualOrdinaryEllAllAxesContourShift432.lean
   SHA d63bb6b35f089561fba1a5013ff3756331d867752c844f9e5ba26a51437281b2; 9173 bytes; imports: ActualPeriodicFourierHorizontalShift432, ActualPhysicalFourierBoxFubini432.
15. ActualOrdinaryEllContourFactor432.lean
   SHA b6f4df4e70446771fa743186ae208dcedae7fa73a799c4460f22f7b9cb776b40; 5734 bytes; imports: ActualOrdinaryEllAllAxesContourShift432.
16. ActualOrdinaryEllTubeToAbsolute432.lean
   SHA ef3ad2dc6668e2ffb6335b319763e1b58359f4c65d05024ae0167806ebf503bf; 7613 bytes; imports: ActualOrdinaryEllContourFactor432, Mathlib.MeasureTheory.Function.LocallyIntegrable.

## Scope and analytic dependency
1–5 actual physical unit gradient finite syzygy, common-root based face gauge transport, actual iPauli invariant trace basis/skew read and C3 ordered contraction. The exact actual nonlinear residual Ward math is Author narrow ACCEPT §§1–5, note T12-actual-ordinary-stationary-physical-Ward-to-universal-Laurent-coefficient-syzygy-dec31.md SHA7cc61466d2030f19515a827f5e5d1b29371b53b71f73d7facf91353f82fd7cd4. True lower matching and full joint stationary nonlinear gauge action still native supplier. Nonlinear C3/C4 common-root trace representation note T12-actual-stationary-C3-C4-nonlinear-invariant-color-trace-and-based-face-Ward-source-dec31.md SHAce13f7d3fcf819c2f7bc609c210279addf8444bd900822a817c269b4d20c8e44; exact native full rank4 pairing/countable gauge invariance still needed. Algebra leaves are not a proof of arbitrary finite Ward conditions. The accepted actual finite physical gradient identities pass to the already proved true absolute cover by exponential periodization tail, signs match independent/dependent physical Laurent contraction exactly.
6–9 actual signed monomial Div absolute countable fiber mass, unique output partition grouping, true explicit four-axis exterior lift pre-sum and grouped absolute countable coefficient. Source depends on actual input coefficient positive width (not signed norm or arbitrary fixture); coefficient exactness/closure and full multi-group coupled analytic proof still mathematical from dual reviewed original E sequence. Native contraction theorem/width through swaps not yet replayed.
10–16 exact original actual ordinary ell coefficient hEll receiver from true positive contour root: actual exponential geometry, literal normalized physical shifted Fourier integral, exact Cauchy rectangle shift and integer period, true Fin.insertNth box Fubini, four axes partial shift, exact full scalar phase and actual tube→slice/continuity/integrability. Author NARROW ACCEPT actual mathematical hEll, prior native gauge X/R/Z/q chain uses this literal hEll receipt. Source note T12-actual-ordinary-ell-positive-contour-and-Fourier-cover-absolute-source-dec31.md SHAc1a683ff09e2c1d97f6606b2d0d93770aceacb4d82a86231e85ba9e1cd4cf858. Terminal actualOrdinaryEllAbsFromTube432 needs genuine actual ell fixed complex tube holomorphy/bound and literal reciprocal periodicity, no generic Fourier shift/integrability hypothesis; Author independently binding actual cumulative metric seam and period. Actual positive contour root source must establish this true tube receipt (actual lower/upper root bounds and actual complex strip, no nonreal Hermitian shortcut). This is one actual analytic supplier, not full selected path generator/guarded hReg or score.


## Correction before candidate PR #2655 archival
Items 12, 14, 15, 16 must use the four corrected canonical files in this archive. Exact SHA above. The rectangle side identity only holds on the signed closed vertical interval, and the actual periodic receipt only compares ±π boundary values for actual partial slices with rest coordinates in the physical cube. The literal regular split is analytic on |Re p_i|<π+w, |Im p_i|<w, not an unrestricted complex plane or globally continued real tube. Author independently NARROW ACCEPT the box correction, partial and slice membership and compact integrability. Native tactics not replayed. The original four files are conditional on stronger, unnecessary premises and must not be used as the actual supplier.
