import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.Var

/-!
# Labels modulo the labels without a field, and the conservation of the stress tensor
-/

namespace TargetReconstruction.Current
open Matrix Complex Paper Cone Function
open Cone.Words
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}

/-- The labels whose field is zero. -/
def nulls (G : Points V) : Submodule ℂ V where
  carrier := {v | IsNull G v}
  zero_mem' := fun k i w y _ => (G k y).map_update_zero w i
  add_mem' := fun ha hb k i w y hy => by rw [MultilinearMap.map_update_add, ha k i w y hy, hb k i w y hy, add_zero]
  smul_mem' := fun c a ha k i w y hy => by rw [MultilinearMap.map_update_smul, ha k i w y hy, smul_zero]

theorem mem_nulls {v : V} : v ∈ nulls G ↔ IsNull G v := Iff.rfl

theorem derives_null (hd : Derives G d) (E : RightAngles o G) (μ : Fin 4) (v : V) (hv : IsNull G v) : IsNull G (d μ v) := by
  intro k i u x hx
  have h := hd μ v k i u x hx
  have z : (fun t : ℝ => G k (update x i (x i + t • axis μ)) (update u i v)) =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [Variation.slideInj hx i μ] with t ht using hv k i u _ ht
  exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq z)

theorem orientation_swap (μ ν ρ σ : Fin 4) : orientation μ ν ρ σ = -orientation ρ ν μ σ := by
  unfold orientation
  have e : (Matrix.of fun i k : Fin 4 => if ![μ,ν,ρ,σ] i = k then (1 : ℂ) else 0) =
      (Matrix.of fun i k : Fin 4 => if ![ρ,ν,μ,σ] i = k then (1 : ℂ) else 0).submatrix (Equiv.swap 0 2) id := by
    ext i k
    fin_cases i <;> rfl
  rw [e, Matrix.det_permute]
  simp

/-- The commuting derivatives of an antisymmetric family add up to zero. -/
theorem curl_zero {Q : Type} [AddCommGroup Q] [Module ℂ Q] (D : Fin 4 → Q →ₗ[ℂ] Q) (hc : ∀ μ ρ v, D μ (D ρ v) = D ρ (D μ v)) (A : Fin 4 → Fin 4 → Q) (ha : ∀ μ ρ, A μ ρ = -A ρ μ) :
    ∑ μ, D μ (∑ ρ, D ρ (A μ ρ)) = 0 := by
  have h : ∑ μ, D μ (∑ ρ, D ρ (A μ ρ)) = -∑ μ, D μ (∑ ρ, D ρ (A μ ρ)) := by
    simp only [map_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hc, ha ρ μ, map_neg, map_neg]
  have h2 : (2:ℂ) • ∑ μ, D μ (∑ ρ, D ρ (A μ ρ)) = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The variation of a conserved current is conserved. -/
theorem variation_zero {Q : Type} [AddCommGroup Q] [Module ℂ Q] (D : Fin 4 → Q →ₗ[ℂ] Q) (a b : Fin 2 → Q →ₗ[ℂ] Q) (X Y : Fin 4 → Fin 2 → Q) (s : Fin 2 → Fin 2 → ℂ) (c : ℂ)
    (ha : ∀ β μ v, a β (D μ v) = D μ (a β v)) (hb : ∀ β μ v, b β (D μ v) = D μ (b β v))
    (hX : ∀ α, ∑ μ, weight μ • D μ (X μ α) = 0) (hY : ∀ α, ∑ μ, weight μ • D μ (Y μ α) = 0) :
    ∑ μ, D μ ((weight μ / c) • ∑ α, ∑ β, s β α • (a β (X μ α) + b α (Y μ β))) = 0 := by
  have e : ∀ μ, D μ ((weight μ / c) • ∑ α, ∑ β, s β α • (a β (X μ α) + b α (Y μ β))) =
      ∑ α, ∑ β, (s β α / c) • (a β (weight μ • D μ (X μ α)) + b α (weight μ • D μ (Y μ β))) := fun μ => by
    simp only [map_smul, map_sum, map_add, ha, hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [← smul_add, smul_smul, smul_smul]
    congr 1
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← map_sum, ← map_sum, hX, hY, map_zero, map_zero, add_zero, smul_zero]

end
end TargetReconstruction.Current
