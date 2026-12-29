import VisibleModes.VisibleCancel

/-! Factor a deterministic singleton out of an arbitrary spectator
reading. The spectator can contain any other subtractions. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {d : ℕ}
local notation "Choices" => Fin d → Fin 3
local notation "Panel" => Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ

theorem visible_split (v : Fin d → Fin 3 → ℂ) (i : Fin d)
    (p : Fin 3 → ℂ) (hp : p ⬝ᵥ v i = 0)
    (f : (Fin d → Fin 3) → ℂ)
    (hf : ∀ u u', (∀ j, j ≠ i → u j = u' j) → f u = f u') :
    ∑ u, visible_choice v u * (p (u i) * f u) = 0 := by
  let e := Equiv.piSplitAt i (fun _ => Fin 3)
  rw [← e.symm.sum_comp (fun u => visible_choice v u * (p (u i) * f u)),
    Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  let u := fun k => e.symm (k,t)
  let r := ∏ j ∈ Finset.univ.erase i, v j (u 0 j)
  have h (k : Fin 3) : u k i = k := by simp [u,e,Equiv.piSplitAt_symm_apply]
  have a (k : Fin 3) (j : Fin d) (hj : j ≠ i) : u k j = u 0 j := by
    simp [u,e,Equiv.piSplitAt_symm_apply,hj]
  have g (k : Fin 3) : visible_choice v (u k) = v i k * r := by
    rw [visible_choice,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),h]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => congrArg (v j) (a k j (mem_erase.mp hj).1))
  calc
    _ = ∑ k, p k * v i k * (r * f (u 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      change visible_choice v (u k) * (p (u k i) * f (u k)) = _
      rw [g,h,hf _ _ (a k)]
      ring
    _ = 0 := by rw [← Finset.sum_mul,← dotProduct, hp,zero_mul]

theorem visible_conj_choice (v : Fin d → Fin 3 → ℂ) (u : Fin d → Fin 3) :
    conj (visible_choice v u) = visible_choice (fun i => conjugated (v i)) u := by
  simp [visible_choice,conjugated]

#print axioms XuGap.visible_split
#print axioms XuGap.visible_conj_choice
end XuGap
