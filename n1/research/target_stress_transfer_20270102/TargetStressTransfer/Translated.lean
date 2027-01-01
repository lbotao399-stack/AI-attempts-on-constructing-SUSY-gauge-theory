import TargetStressTransfer.Generator

/-! Real translations preserve the exact closed windows. Matrix elements below use the same signs as Recon.Gives. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate
theorem translated_low {F : ℝ} {v : H} (h : v ∈ U.low F) (x : E4) :
    U.trans x v ∈ U.low F := by
  intro f hf
  change smear U f (U.trans x v) = 0
  rw [smear_trans, show smear U f v = 0 from h f hf, map_zero]

theorem translated_band (F : ℝ) (v : H) (x : E4) :
    band U F (U.trans x v) = U.trans x (band U F v) := by
  letI := TargetStressDecay.complete U F
  have h : U.trans x (v-band U F v) ∈ (U.low F)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    rw [Move.inner_trans]
    exact (Submodule.mem_orthogonal _ _).mp
      ((U.low F).sub_starProjection_mem_orthogonal v) _ (translated_low U hw _)
  have s : band U F (U.trans x (v-band U F v)) = 0 :=
    (U.low F).starProjection_apply_eq_zero_iff.mpr h
  rw [map_sub,map_sub,fix U (translated_low U (mem U _ _) _)] at s
  exact sub_eq_zero.mp s

def orbit (A : Op) (v : H) (x : E4) : H := U.trans x (A (U.trans (-x) v))

def entry (A : Op) (v w : H) (x : E4) : ℂ := ⟪U.trans (-x) v,A (U.trans (-x) w)⟫_ℂ

omit [CompleteSpace H] in
theorem orbit_continuous (A : Op) (w : H) : Continuous (orbit U A w) := by
  let f : E4 → H := fun x => A (U.trans (-x) w)
  have c : Continuous f := A.continuous.comp ((U.trans_continuous w).comp continuous_neg)
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have a := tendsto_iff_norm_sub_tendsto_zero.mp (c.tendsto x)
  have b := tendsto_iff_norm_sub_tendsto_zero.mp ((U.trans_continuous (f x)).tendsto x)
  have h := a.add b
  rw [zero_add] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U.trans y (f x)) _).trans ?_
  change ‖U.trans y (f y)-U.trans y (f x)‖ + _ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact le_rfl

omit [CompleteSpace H] in
theorem orbit_bound (A : Op) (w : H) (x : E4) : ‖orbit U A w x‖ ≤ ‖A‖ * ‖w‖ := by
  rw [orbit,LinearIsometryEquiv.norm_map]
  simpa using A.le_opNorm (U.trans (-x) w)

omit [CompleteSpace H] in
theorem entry_bound (A : Op) (v w : H) (x : E4) :
    ‖entry U A v w x‖ ≤ ‖v‖ * (‖A‖ * ‖w‖) := by
  have h : entry U A v w x = ⟪v,orbit U A w x⟫_ℂ := (Move.inner_trans U x _ v).symm
  rw [h]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (orbit_bound U _ _ _) (norm_nonneg _))

end
end TargetStressTransfer

#print axioms TargetStressTransfer.translated_low
#print axioms TargetStressTransfer.translated_band
#print axioms TargetStressTransfer.orbit
#print axioms TargetStressTransfer.entry
#print axioms TargetStressTransfer.orbit_continuous
#print axioms TargetStressTransfer.orbit_bound
#print axioms TargetStressTransfer.entry_bound
