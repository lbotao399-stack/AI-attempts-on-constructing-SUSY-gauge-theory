import ChargeLimit.BornUnique

/-! The two chiral charge actions on the upper bilinear applied to
the vacuum. No invariance of the original domain under Q is assumed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}

def upper (V : Kinematics R) (f : Test) : R.domain :=
  R.field (.bilinear true) f (vacuum V)

def response (V : Kinematics R) (α : Fin 2) (f : Test) : R.domain :=
  varied R 1 α true f (vacuum V)

lemma charge_upper (W : SectorBase R) (A : Supersymmetry R) (α : Fin 2) (f : Test) :
    A.Q α (upper (kinBase W) f) = A.w • (response (kinBase W) α f:R.H) := by
  let V := kinBase W
  apply (domain_dense W).eq_of_inner_right ℂ
  intro x hx
  let ψ : R.domain := ⟨x,hx⟩
  have he := transformation_eq A α f ψ (vacuum V)
  rw [(A.vacuum α (vacuum V) rfl).1,inner_zero_right,sub_zero] at he
  rw [inner_smul_right]
  exact he.trans (congrArg (A.w * ·) (varied_inner R 1 α true f ψ (vacuum V)).symm)

lemma adjoint_upper (W : SectorBase R) (A : Supersymmetry R) (α : Fin 2) (f : Test) :
    A.Qstar α (upper (kinBase W) f) = 0 := by
  let V := kinBase W
  apply (domain_dense W).eq_of_inner_left ℂ
  intro x hx
  let ψ : R.domain := ⟨x,hx⟩
  have he := A.transformation α false (mirror f) f (vacuum V) ψ
    (fun u => by simp)
  rw [← A.adjoint,(A.vacuum α _ rfl).2,inner_zero_left,zero_sub] at he
  rw [inner_zero_left]
  exact (A.adjoint α _ ψ).trans (neg_eq_zero.mp he)

theorem finite_upper (W : SectorBase R) (A : Supersymmetry R) (α : Fin 2)
    (hf : f ∈ supported n) :
    (singleAt R A.z A.y α n true f (vacuum (kinBase W)):R.H) =
      A.w • (response (kinBase W) α f:R.H) := by
  rw [← charge_upper W A]
  exact (weak_action W (direct_limit A α) (A.vacuum α _ rfl).1
    (field_adj (kinBase W) (.bilinear true) f)
    (field_at (kinBase W) _ _ hf)).symm

end ChargeLimit.Born
