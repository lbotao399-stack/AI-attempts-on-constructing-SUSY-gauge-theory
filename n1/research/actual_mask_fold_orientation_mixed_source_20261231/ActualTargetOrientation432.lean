import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
open Complex Matrix
open scoped Matrix BigOperators
noncomputable section
namespace ActualTargetOrientation432
def e : Fin 4 → ℂ := ![1,1,1,-1]
def orientation (μ ν ρ σ : Fin 4) : ℂ :=
  (Matrix.of fun i k : Fin 4 => if ![μ,ν,ρ,σ] i = k then (1 : ℂ) else 0).det
theorem e_sq (l : Fin 4) : e l*e l=1 := by fin_cases l <;> norm_num [e]
theorem orientation_reflected (μ ν ρ σ : Fin 4) :
    -e μ * e ν * orientation μ ν ρ σ =
      e ρ * e σ * orientation μ ν ρ σ := by
  classical
  let q : Fin 4 → Fin 4 := ![μ,ν,ρ,σ]
  by_cases h : Function.Injective q
  · let E := Equiv.ofBijective q ⟨h,Finite.injective_iff_surjective.mp h⟩
    have hp : (∏ i, e (q i)) = ∏ i, e i := E.prod_comp e
    have hprod : e μ * e ν * e ρ * e σ = -1 := by
      simpa [q,Fin.prod_univ_four,e] using hp
    have hsign : -e μ * e ν = e ρ*e σ := by
      calc
        -e μ*e ν = -(e μ*e ν*e ρ*e σ)*(e ρ*e σ) := by
          calc
            _ = -e μ*e ν*(e ρ*e ρ)*(e σ*e σ) := by rw [e_sq,e_sq]; ring
            _ = _ := by ring
        _ = _ := by rw [hprod]; ring
    rw [hsign]
  · rw [Function.not_injective_iff] at h
    obtain ⟨i,j,he,hne⟩ := h
    have hz : orientation μ ν ρ σ=0 := by
      unfold orientation
      apply Matrix.det_zero_of_row_eq hne
      funext k
      change (if q i = k then (1:ℂ) else 0) = if q j=k then 1 else 0
      rw [he]
    simp [hz]
end ActualTargetOrientation432
end
#print axioms ActualTargetOrientation432.orientation_reflected
