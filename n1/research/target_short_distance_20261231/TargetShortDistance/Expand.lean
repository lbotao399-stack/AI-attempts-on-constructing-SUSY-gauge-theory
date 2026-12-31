import TargetShortDistance.Linear
import TargetShortDistance.Running

/-! Finite expansions with the reflected pair indexed in reverse order. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev IJ := Fin 2 × Fin 2

def tab : IJ ≃ (Fin 2 → Fin 2) where
  toFun u := ![u.1,u.2]
  invFun w := (w 0,w 1)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

def quad : (IJ × IJ) ≃ (Fin 4 → Fin 2) where
  toFun r := ![r.1.2,r.1.1,r.2.1,r.2.2]
  invFun w := ((w 1,w 0),(w 2,w 3))
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

abbrev Multi (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  MultilinearMap ℂ (fun _ : Fin m => V) ℂ

theorem expand {m : ℕ} (M : Multi m V) (c : Fin m → Row) (A : Fin m → Fin 2 → V) :
    M (fun i => ∑ k, c i k • A i k) =
    ∑ w : Fin m → Fin 2, (∏ i, c i (w i)) * M (fun i => A i (w i)) := by
  rw [M.map_sum (α := fun _ => Fin 2) (fun i k => c i k • A i k)]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact M.map_smul_univ (fun i => c i (w i)) (fun i => A i (w i))

def coeff (c : Row) (u : IJ) : ℂ := conj (c u.1) * c u.2

theorem expand_pair (M : Multi 2 V) (c : Row) (U W : Fin 2 → V) :
    M ![∑ i, conj (c i) • U i,∑ i, c i • W i] =
      ∑ u : IJ, coeff c u * M ![U u.1,W u.2] := by
  let d : Fin 2 → Row := ![fun i => conj (c i),c]
  let A : Fin 2 → Fin 2 → V := ![U,W]
  have e : ![∑ i, conj (c i) • U i,∑ i, c i • W i] =
      fun i => ∑ k, d i k • A i k := by funext i; fin_cases i <;> rfl
  rw [e,expand,← Equiv.sum_comp tab]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_two]
  have he : (fun i => A i (tab u i)) = ![U u.1,W u.2] := by funext i; fin_cases i <;> rfl
  rw [he]
  rfl

end
end TargetReconstruction.ShortTest
