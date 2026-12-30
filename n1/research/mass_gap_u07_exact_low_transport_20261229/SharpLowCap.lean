import XuGap.SharpLowTransfer

/-!
# The optimal norm budget from the low angle, also off the good event

The inverse solve is used only on the small correction. The estimate
depends on the size of the observed input P v, even at rank zero.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (F : E →ₗ[ℂ] E) {P : E →ₗ[ℂ] E} (hp : Orthogonal P)
include hp

theorem lost_part (v : E) :
    hidden P (recover hc hc' P F v) = clamp c (correction P F) (recover hc hc' P F v) := by
  rw [hidden_apply,preserve hc hc' F hp]
  rw [sub_eq_iff_eq_add,add_comm]
  exact sub_eq_iff_eq_add.mp (recover_equation hc hc' P F v)

theorem lost_square (v : E) :
    ‖hidden P (recover hc hc' P F v)‖^2 ≤ c^2 * ‖recover hc hc' P F v‖^2 := by
  rw [lost_part hc hc' F hp,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (cap _ hc _) 2

theorem norm_budget (v : E) :
    (1-c^2) * ‖recover hc hc' P F v‖^2 ≤ ‖P v‖^2 := by
  have h := hp.norm_split (recover hc hc' P F v)
  rw [preserve hc hc' F hp] at h
  linarith only [h,lost_square hc hc' F hp v]

theorem norm_full (v : E) :
    (1-c^2) * ‖recover hc hc' P F v‖^2 ≤ ‖v‖^2 :=
  (norm_budget hc hc' F hp v).trans (hp.bound v)

theorem norm_correction (v : E) :
    (1-c^2) * ‖recover hc hc' P F v - P v‖^2 ≤ c^2 * ‖P v‖^2 := by
  have h := hp.norm_split (recover hc hc' P F v)
  rw [hidden_apply,preserve hc hc' F hp] at h
  have ht := norm_budget hc hc' F hp v
  rw [← h] at ht
  linarith only [ht]

omit [FiniteDimensional ℂ E] in
theorem cap_necessary (T : E →ₗ[ℂ] E) (A : ℝ) (v : E)
    (hk : ∀ u, P u = 0 → T u = 0) (hv : T v = v)
    (hn : ∀ u, ‖T u‖^2 ≤ A * ‖u‖^2) : ‖v‖^2 ≤ A * ‖P v‖^2 := by
  have he := hk (hidden P v) (hp.kill v)
  rw [hidden_apply,map_sub,hv,sub_eq_zero] at he
  have hh := hn (P v)
  rwa [← he] at hh

#print axioms XuGap.SharpLow.lost_part
#print axioms XuGap.SharpLow.lost_square
#print axioms XuGap.SharpLow.norm_budget
#print axioms XuGap.SharpLow.norm_full
#print axioms XuGap.SharpLow.norm_correction
#print axioms XuGap.SharpLow.cap_necessary

end XuGap.SharpLow
