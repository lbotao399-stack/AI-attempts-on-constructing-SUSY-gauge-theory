import TargetShortDistance.Expand

/-! Change basis in the reflected four-point function, including both conjugations. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable (o : Ops V)

def cross (o : Ops V) (U W : Fin 2 → V) (r t : IJ) : Fin 4 → V :=
  ![o.star (W r.2),o.star (U r.1),U t.1,W t.2]

theorem expand_cross (M : Multi 4 V) (c : Row) (U W : Fin 2 → V) :
    M ![o.star (∑ i, c i • W i),o.star (∑ i, conj (c i) • U i),
        ∑ i, conj (c i) • U i,∑ i, c i • W i] =
      ∑ r : IJ, ∑ t : IJ, (conj (coeff c r) * coeff c t) * M (cross o U W r t) := by
  let d : Fin 4 → Row := ![fun i => conj (c i),c,fun i => conj (c i),c]
  let A : Fin 4 → Fin 2 → V := ![fun i => o.star (W i),fun i => o.star (U i),U,W]
  have e : ![o.star (∑ i, c i • W i),o.star (∑ i, conj (c i) • U i),
      ∑ i, conj (c i) • U i,∑ i, c i • W i] =
      fun i => ∑ k, d i k • A i k := by
    rw [map_sum,map_sum]
    simp only [map_smulₛₗ,starRingEnd_self_apply]
    funext i
    fin_cases i <;> rfl
  rw [e,expand,← Equiv.sum_comp quad,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  have he : (fun i => A i (quad (r,t) i)) = cross o U W r t := by
    funext i
    fin_cases i <;> rfl
  rw [he,Fin.prod_univ_four]
  congr 1
  change conj (c r.2) * c r.1 * conj (c t.1) * c t.2 = _
  rw [coeff,coeff,map_mul,starRingEnd_self_apply]
  ring

end
end TargetReconstruction.ShortTest
