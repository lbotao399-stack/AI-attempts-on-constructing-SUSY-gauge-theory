import GoT.Defs
import GoT.Lib.Terms

/-! # Smooth vectors are dense

An orbit averaged against a small bump is smooth and close to the vector. -/

noncomputable section

open scoped ContDiff InnerProductSpace Convolution

open MeasureTheory Metric GoT GoT.PoincareRep

namespace SectorRoot

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

theorem dense_smooth : Dense (U.smooth : Set H) := by
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  let g : E4 → H := fun x => U.trans x v
  have gc : Continuous g := U.trans_continuous v
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp (gc.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  let φ : ContDiffBump (0 : E4) := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
  let F : E4 → H := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have g0 : g 0 = v := by
    have h := U.trans_add 0 0 v
    rw [add_zero] at h
    exact ((U.trans 0).injective h).symm
  have near : dist (F 0) (g 0) ≤ ε / 2 := φ.dist_normed_convolution_le gc.aestronglyMeasurable fun x hx => (hr hx).le
  have smooth : ContDiff ℝ ∞ F := φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed gc.locallyIntegrable
  have int (y : E4) : Integrable fun t => φ.normed volume t • g (y - t) :=
    (φ.continuous_normed.smul (gc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right
  have orbit (y : E4) : U.trans y (F 0) = F y := by
    have e := (U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (int 0)
    refine Eq.trans e.symm (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    change U.trans y ((φ.normed volume t : ℝ) • U.trans (0 - t) v) = (φ.normed volume t : ℝ) • U.trans (y - t) v
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, ← U.trans_add, zero_sub, sub_eq_add_neg]
  refine ⟨F 0, ?_, ?_⟩
  · change ContDiff ℝ ∞ fun y => U.trans y (F 0)
    simpa only [orbit] using smooth
  · rw [dist_comm, ← g0]
    exact near.trans_lt (half_lt_self hε)

end SectorRoot
