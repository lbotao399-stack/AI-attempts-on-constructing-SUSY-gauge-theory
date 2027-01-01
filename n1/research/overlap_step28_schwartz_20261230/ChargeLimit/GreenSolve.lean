import ChargeLimit.GreenRelax

/-! The inverse on free data, extended by zero on all fixed inputs and outputs. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma relax_mixes (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    L.Mixes (L.relax s X F) := by
  intro n Y Z
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (L.gain_pos _).le (norm_nonneg _))).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact localized (f:=(L.relax s X F)^[n]) (pow_nonneg L.ratio_pos.le n) i n Y Z
    (L.relax_powers hs hx _ _ _ n)
    (L.relax_cone hs hx n (fun _ _ => rfl) (fun _ hj => splice_eq hj Y Z))

def answer (s : ℝ) (X F : Field N) := limit (L.relax s X F)

lemma answer_fixed (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    L.relax s X F (L.answer s X F) = L.answer s X F := (L.relax_mixes hs hx F).fixed

lemma answer_free (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    Free (L.answer s X F) := by
  rw [← L.answer_fixed hs hx F]
  exact L.relax_free _ _ _ _

lemma answer_eq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (F : Field N) :
    block c s X (L.answer s X F) = mask N F := by
  have h := L.answer_fixed hs hx F
  rw [relax,(L.answer_free hs hx F).eq,sub_eq_self] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left L.step_pos.ne')

def green (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) : Field N →L[ℝ] Field N :=
  LinearMap.toContinuousLinearMap {
    toFun := L.answer s X
    map_add' := fun F G => by
      apply L.block_injective hs hx (L.answer_free hs hx _) ((L.answer_free hs hx _).add (L.answer_free hs hx _))
      rw [map_add,L.answer_eq hs hx,L.answer_eq hs hx,L.answer_eq hs hx,map_add]
    map_smul' := fun t F => by
      rw [RingHom.id_apply]
      apply L.block_injective hs hx (L.answer_free hs hx _) ((L.answer_free hs hx _).smul _)
      rw [map_smul,L.answer_eq hs hx,L.answer_eq hs hx,map_smul] }

end Bounds

end ChargeLimit.Chart
