# Direct compiled-color donor client: one soft plus exact joined retained instruction law and norm

Dependency audit (read-only, no replay): b1-native432/OriginalActualRepairInstructionLaw851.lean SHA d82a5ddf8cd5f2455715a24592299992917acb6b067f56d223b6cffd4a5267d5, olean26cc09adb6c1b86c5a20cec3b5f9e3db6f8cca26e6d03826e32970a1a7b6edb8; exact local recursive imports24, all .olean available. OriginalActualRepairColorNormalized851.lean SHA06d2c6dc1f1b0bc385ddcd15ed7352a955fa9f5e38ae1e7bf7f9b8310ddd9292, olean51127342f73e4bdd99f56340e9ed92a44ff14cc17a1f2d49f3d9f50a9486f151; local9 all objects. OriginalActualRepairColorLeafLaw851.lean SHA050a5bd5d43f1228e3ac0906585f0ca7b6639e0efb2aecd9b50bbb9242a13000, oleanefc57e6ff3ad71b6d7e4c16b912c9f6947e1e5d5481cd74cca40ec8dc4bee22b; local11 all objects, v432-v237 log standard axioms all four, specifically actualJointLeafMarginal/actualArbitraryCyclicLeafTest. Existing full instruction consumer imports InstructionLaw851. Add ColorLeafLaw851 for exact arbitrary retained tuple marginal (only extra two local finite color modules versus normalized bank). ActualSignedTagGroup only needed if instantiating G concretely, not for arbitrary fixed G theorem. In full dependent roster, mirror original local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _ if elaboration needs it, besides NeZero 384*n. ActualLiteralPaperSoftKernel432 root replay; exact donor client should use current b1-native432 and minimal-hardtwo432 LEAN_PATH with cached Mathlib plus author native Paper objects. Nothing additional from huge dynamic marked geometry closure is imported.

## 1. Literal retained whole tuple, not normalized individual color likelihoods

Actual compiled GapTree n physically represents repeated missing positions within one real open word: at join m,n delete exactly position m and retain left/right subwords by gapWordEquiv. At leaf retain whole positional Words n, not per-site independent colors. For cycle q+1 (q>0) its initial deleted position0 must be truly unread; prior rotation can move any actual missing position0. Actual leafRead t (Fin.tail w) is exactly all retained leaf words together. Existing actualArbitraryCyclicLeafTest is arbitrary real function of that tuple; complex extension by real+imag. Let H(u) be full signed physical coefficient of actual retained words (may read several runs jointly and interpolate prefix/owner occurrences), fixed held R,V, and let Q(w) actual soft predictor possibly still depend on missing word values. Normalized soft integral first at SAME full w, then H retained read independent of actual missing positions; only then cyclic law marginal applies. No conditional denominator and no independent Q draw.

Before any actual GapTree, if two observed physical positions are same original record, their two reads agree exactly; any prescribed incompatible values yield zero joint event and hence zero signed weighted integral. Same adjacent observed positions stay same run; distinct graph components need true missing positions proved by physical graph halo. Whole occupied cycle has no cut; use earlier actualCyclicOwnerSoft with full w. No special uniform gap assumption. After valid deletion, a prefix and owner using same leaf/slot are two functions of *one u*. Never multiply separate marginal distributions unless actual disjoint component grouping proves it. For all retained joint functions replacing each read once by its own deterministic component reading of same u proves correct overlap.

## 2. Candidate Lean leaf, exact compiled original joints and one physical soft measure

Only direct imports of existing finite cyclic donor and actual soft kernel. The proof of complex extension is exactly the earlier original ActualOccupiedInstructionComponentSeparation432 source but using compiled LeafLaw, no new graph assumption. Additional norm result uses actual leaf mass and nonneg.

```lean
import ActualLiteralPaperSoftKernel432
import OriginalActualRepairColorLeafLaw851
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.BigOperators

noncomputable section
namespace Step17Source.Occupied.Reindex.HeldHaar
open MeasureTheory Complex
open XuGap.ActualRepairColorWord851
open scoped BigOperators

theorem actualJoinedCyclicComplexRead {q : ℕ} (hq : 0<q)
    (t : GapTree q) (H : LeafWords t→ℂ) :
    (∑ w : Words (q+1),(cycLaw (q+1) w:ℂ) *
      H (leafRead t (Fin.tail w))) =
      ∑ u : LeafWords t,(leafLaw t u:ℂ)*H u := by
  apply Complex.ext
  · simpa [Complex.re_sum,Complex.mul_re] using
      actualArbitraryCyclicLeafTest hq t (fun u=>(H u).re)
  · simpa [Complex.im_sum,Complex.mul_im] using
      actualArbitraryCyclicLeafTest hq t (fun u=>(H u).im)

/-- Eliminate actual physical soft draw first, then exact original
    retained cyclic tuple. Q can depend on the FULL cycle word. -/
theorem actualCyclicLeafSoftShared {q : ℕ} (hq : 0<q) (t : GapTree q)
    (M : ℕ+) (y : ℝ) (hy : 0≤y)
    (H : LeafWords t→ℂ) (Q : Words (q+1)→Paper.GaugeField M) :
    (∑ w : Words (q+1), (cycLaw (q+1) w:ℂ) *
      (∫ W : Paper.GaugeField M,
        H (leafRead t (Fin.tail w)) *
          (ownerRosterDensity y (Q w) W:ℂ)
        ∂Paper.gaugeMeasure M)) =
      ∑ u : LeafWords t,(leafLaw t u:ℂ)*H u := by
  calc
    _ = ∑ w : Words (q+1), (cycLaw (q+1) w:ℂ) *
          H (leafRead t (Fin.tail w)) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [integral_const_mul,integral_complex_ofReal,
        ownerGaugeKernelUnit M y hy,Complex.ofReal_one,mul_one]
    _ = _ := actualJoinedCyclicComplexRead hq t H

/-- One original physical retained coordinate cannot have two
    incompatible values in the shared prefix/new owner. Pure
    joint restriction, regardless of signed coefficient H. -/
theorem actualCyclicOverlapIncompatible {q : ℕ}
    (M : ℕ+) (y : ℝ) (i j : Fin q) (hij : i=j)
    (b c : Color) (hbc : b≠c)
    (H : Words q→ℂ) (Q : Words q→Paper.GaugeField M) :
    (∑ w : Words q,(cycLaw q w:ℂ) *
      (∫ W : Paper.GaugeField M,
        (if w i=b ∧ w j=c then H w else 0) *
          (ownerRosterDensity y (Q w) W:ℂ)
        ∂Paper.gaugeMeasure M)) = 0 := by
  have h (w : Words q) : ¬(w i=b ∧ w j=c) := by
    intro hw
    apply hbc
    exact hw.1.symm.trans ((congrArg w hij).trans hw.2)
  simp_rw [if_neg (h _), zero_mul, integral_zero, mul_zero]
  simp

theorem actualLeafLaw_nonneg {q : ℕ} (t : GapTree q) :
    ∀ u : LeafWords t,0≤leafLaw t u := by
  induction t with
  | leaf n =>
    intro u
    change 0≤openLaw n u
    unfold openLaw
    positivity
  | join m n a b ha hb =>
    intro u
    exact mul_nonneg (ha u.1) (hb u.2)

/-- No factor 4^(cycle length) or number of retained leaves. -/
theorem actualCyclicLeafSoftShared_cap {q : ℕ} (hq : 0<q)
    (t : GapTree q) (M : ℕ+) (y : ℝ) (hy : 0≤y)
    (H : LeafWords t→ℂ) (Q : Words (q+1)→Paper.GaugeField M)
    (B : ℝ) (hH : ∀u,‖H u‖≤B) :
    ‖∑ w : Words (q+1), (cycLaw (q+1) w:ℂ) *
      (∫ W : Paper.GaugeField M,
        H (leafRead t (Fin.tail w)) *
          (ownerRosterDensity y (Q w) W:ℂ)
        ∂Paper.gaugeMeasure M)‖ ≤ B := by
  rw [actualCyclicLeafSoftShared hq t M y hy H Q]
  calc
    _ ≤ ∑ u : LeafWords t, ‖(leafLaw t u:ℂ)*H u‖ :=
      norm_sum_le Finset.univ _
    _ ≤ ∑ u : LeafWords t, leafLaw t u * B := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (actualLeafLaw_nonneg t u)]
      exact mul_le_mul_of_nonneg_left (hH u) (actualLeafLaw_nonneg t u)
    _ = B := by rw [←Finset.sum_mul,actualLeafMass,mul_one]
end Step17Source.Occupied.Reindex.HeldHaar
```
Tactic caveat for incompatible sum: simp_rw [if_neg (h _)] may fail binder instantiation; robust replace with `have hz : ∀w:Words q,(if w i=b ∧ w j=c then H w else 0)=0 := fun w=>if_neg (h w); simp_rw [hz,zero_mul,integral_zero,mul_zero]; simp`, or calc sum_congr and `simp [h w]` then simp. No compiler claim.

## 3. Quantitative consequence for actual finite root cap

For test H complete selected coefficient with fixed root price, actual leafLaw is nonnegative and sums1, so E|H|≤B and |E H|≤B; the same is true for finite output vector by componentwise triangle then sum over all output slots, provided existing actual per-tuple all-target L1 cap. If H=prefix*local mark, apply bound only to whole same tuple, or Hölder on actual leaf law (positive normalized), not separate owner expectation unless actual independent leaves. One marked derivative remains in H on actual smooth guard, not differentiated instruction mask. Physical soft kernel mass1 only removes W when H independent of W; if actual reconstruction H reads W, no removal, use original selected positive density/profile/rare estimates at held W and integrate true kernel. This exact client supplies finite normalized instruction restriction and boundedness independently of physical interacting scalar; no actual all-owner summed Hreg or original T12/B08 closure.


Scope: exact analytical source and native-client candidates. Independent Author/B1 peer review of applicable source claims; no full native row registration or gate score credit.
