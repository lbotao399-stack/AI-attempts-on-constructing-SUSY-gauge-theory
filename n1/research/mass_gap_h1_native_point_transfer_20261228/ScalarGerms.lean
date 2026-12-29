import XuGap.RadialBasis

/-! Select a subset of the original radial list, keeping the functions themselves on every compact interval. Only the coefficient comparison takes place on a common tail. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {n k : ℕ} {f : Fin n → ℝ → ℂ}

def lateZero : Submodule ℂ (ℝ → ℂ) where
  carrier := {g | ∀ᶠ t in atTop, g t = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' a b := by
    filter_upwards [a,b] with t ht hu
    simp [ht,hu]
  smul_mem' c _ h := by
    filter_upwards [h] with t ht
    simp [ht]

theorem germ_independent (h : LinearIndependent ℂ (lateZero.mkQ ∘ f)) : RadialBasis f := by
  intro b hb
  apply Fintype.linearIndependent_iff.mp h b
  simp only [Function.comp_apply,← map_smul,← map_sum]
  apply (Submodule.Quotient.mk_eq_zero lateZero).mpr
  change ∀ᶠ t in atTop, (∑ i, b i • f i) t = 0
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hb

theorem finite_basis_rows {U : Type} [AddCommGroup U] [Module ℂ U] (v : Fin n → U) :
    ∃ k, ∃ i : Fin k → Fin n, Function.Injective i ∧
      LinearIndependent ℂ (v ∘ i) ∧ ∀ j, ∃ a : Fin k → ℂ, ∑ l, a l • v (i l) = v j := by
  obtain ⟨ι,z,hz,hs,hl⟩ := exists_linearIndependent' ℂ v
  letI := Fintype.ofInjective z hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,z ∘ e,hz.comp e.injective,hl.comp e e.injective,?_⟩
  intro j
  apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ (z ∘ e))).mp
  have r : Set.range (v ∘ (z ∘ e)) = Set.range (v ∘ z) := e.surjective.range_comp (v ∘ z)
  rw [r,hs]
  exact Submodule.subset_span (Set.mem_range_self j)

#print axioms XuGap.NativeSchwartz.lateZero
#print axioms XuGap.NativeSchwartz.germ_independent
#print axioms XuGap.NativeSchwartz.finite_basis_rows
end XuGap.NativeSchwartz
