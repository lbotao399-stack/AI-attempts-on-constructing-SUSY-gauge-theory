import TargetWindowComparison.Stages
import TargetReconstruction.AverageInputs
import TargetReconstruction.BoundaryValues.Tensor

/-! The actual time-ordered lattice reading of every finite word of physical linear combinations. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {R : ℝ} {f : Fin m → Test}

theorem compact_tensor (h : Layout R f) : tsupport (Boundary.tensor f) ⊆ box f := by
  apply closure_minimal _ (isCompact_univ_pi h.compact).isClosed
  intro x hx i _
  apply subset_tsupport
  intro h0
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)

theorem time_ordered (h : Layout R f) : Paper.TimeOrdered (Boundary.tensor f) := by
  have e := compact_tensor h
  refine ⟨(isCompact_univ_pi h.compact).of_isClosed_subset (isClosed_tsupport _) e,?_⟩
  intro x hx i k hik
  exact (h.sep i k hik).2.2 _ (e hx i (Set.mem_univ _)) _ (e hx k (Set.mem_univ _))

abbrev Label := Field → ℂ

def weightWord (x : Fin m → Label) (l : Fin m → Field) : ℂ :=
  (∏ i, x i (l i)) / (∏ i, timeFactor (l i))

theorem unit_expand (x : Label) : x = ∑ l : Field, x l • unit l := by
  ext k
  simp [Finset.sum_apply,unit,Pi.single_apply]

theorem undo (x : Fin m → Label) (l : Fin m → Field) :
    weightWord x l * (∏ i, timeFactor (l i)) = ∏ i, x i (l i) :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Average.Sector.factor_ne _)

theorem expand_value (E : Away G) (h : Layout R f) (j : Label →ₗ[ℂ] V)
    (x : Fin m → Label) :
    value G (word (fun i => j (x i)) f) =
      ∑ l : Fin m → Field, (∏ i, x i (l i)) * value G (word (fun i => j (unit (l i))) f) := by
  have e (i : Fin m) : j (x i) = ∑ l : Field, x i l • j (unit l) := by
    conv => lhs; rw [unit_expand (x i),map_sum]
    simp only [map_smul]
  let M := smear E h
  change M (fun i => j (x i)) = _
  simp_rw [e]
  rw [M.map_sum (α := fun _ => Field) (fun i l => x i l • j (unit l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact M.map_smul_univ (fun i => x i (l i)) (fun i => j (unit (l i)))

end
end TargetReconstruction.ShortTest
