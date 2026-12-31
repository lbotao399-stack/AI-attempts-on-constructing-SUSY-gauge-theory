import ChargeLimit.BornWords

/-! The two measured identities in one sector. Replacing the two
current coefficients by a common multiple scales the three-point
reading by that same multiple. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}

lemma norm_value (W : SectorBase R) (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    Moment.value R (normWord α hf) = (‖(response (kinBase W) α f:R.H)‖:ℂ)^2 := by
  rw [normWord,pair_eq _ _ (kinBase W),inner_self_eq_norm_sq_to_K]
  rfl

lemma derivative_value (W : SectorBase R) (a : Supersymmetry R) (α : Fin 2)
    (hf : HasCompactSupport (⇑f)) :
    Moment.value R (derivativeWord α hf) = (‖a.w‖:ℂ)^2 * Moment.value R (normWord α hf) := by
  rw [derivativeWord,normWord,pair_eq _ _ (kinBase W),pair_eq _ _ (kinBase W)]
  exact energy_identity W a α hf

lemma action_value (W : SectorBase R) (a : Supersymmetry R) (α : Fin 2) (hf : f ∈ supported n) :
    Moment.value R (actionWord a.z a.y α n (supported.compact hf)) =
      a.w * Moment.value R (normWord α (supported.compact hf)) := by
  rw [actionWord,normWord,pair_eq _ _ (kinBase W),pair_eq _ _ (kinBase W),
    finite_upper W a α hf,inner_smul_right]
  rfl

theorem action_scale_eq (t z y : ℂ) (α : Fin 2) (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    actionWord (t*z) (t*y) α n hf = t • actionWord z y α n hf := by
  rw [actionWord,actionWord,pair,pair,← mul_smul_comm]
  congr 1
  funext R
  rw [Pi.smul_apply,split_single R (t*z),split_single R z,smul_add,smul_smul,smul_smul]

end ChargeLimit.Born
