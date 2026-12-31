import ChargeLimit.SpatialResidual

/-! A purely imaginary first variation annihilates the real
defect that bounds the error in the sum of two increments. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

theorem residual_slope {f g : ℝ → ℂ} {d : ℂ} (hg : HasDerivAt g d 0)
    (hr : d.re = 0) (hb : ∀ r, ‖f r - g r‖ ≤ (g 0).re - (g r).re) :
    HasDerivAt f d 0 := by
  have he : f 0 - g 0 = 0 := norm_le_zero_iff.mp (by simpa using hb 0)
  have hq : HasDerivAt (fun r => (g r).re) 0 0 := by
    have hf : HasDerivAt (fun r => (g r).re) d.re 0 :=
      reCLM.hasFDerivAt.comp_hasDerivAt _ hg
    rwa [hr] at hf
  have hu : HasDerivAt (fun r => f r - g r) 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hq.tendsto_slope_zero.norm
    rw [norm_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards with r
    rw [he,sub_zero,zero_add,norm_smul,norm_smul,norm_sub_rev (g r).re]
    exact mul_le_mul_of_nonneg_left ((hb r).trans (le_abs_self _)) (norm_nonneg _)
  change HasDerivAt (f - g) 0 0 at hu
  simpa using hu.add hg

namespace ShiftLaw
variable (w : ShiftLaw G S)

include w in
lemma combined (C : Carrier G) (ht : 0 < t) {x : D} {a b : Three} {p q : ℝ}
    (ha : HasDerivAt (orbitEntry G S t a x x) (I * p) 0)
    (hb : HasDerivAt (orbitEntry G S t b x x) (I * q) 0) :
    HasDerivAt (orbitEntry G S t (a+b) x x) (I * ((p+q : ℝ) : ℂ)) 0 := by
  rw [ofReal_add,mul_add]
  refine residual_slope ((ha.add hb).sub_const (G x (S t 0 x))) (by simp) ?_
  intro r
  dsimp only [orbitEntry]
  rw [smul_add]
  refine (w.residual C ht x _ _).trans_eq ?_
  simp only [Pi.add_apply,orbitEntry,zero_smul,sub_re,add_re]
  ring

end ShiftLaw
end ChargeLimit.Heat
