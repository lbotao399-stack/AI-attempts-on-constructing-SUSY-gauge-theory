import SelectedSector.Common

/-! Test central projections on a countable generating family. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {Λ : Type} [m : MeasurableSpace Λ] {μ : Measure Λ}

structure Cells (Λ : Type) [m : MeasurableSpace Λ] where
  sets : ℕ → Set Λ
  full : sets 0 = univ
  pi : IsPiSystem (range sets)
  generate : m = MeasurableSpace.generateFrom (range sets)

variable (A : Cells Λ)

theorem Cells.measurable (i : ℕ) : MeasurableSet (A.sets i) := by
  have h : @MeasurableSet Λ (MeasurableSpace.generateFrom (range A.sets)) (A.sets i) :=
    MeasurableSpace.measurableSet_generateFrom ⟨i,rfl⟩
  rwa [←A.generate] at h

theorem Cells.unique {f g : Λ → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ i, (∫ l in A.sets i, f l ∂μ) = ∫ l in A.sets i, g l ∂μ) :
    f =ᵐ[μ] g := by
  have ht : (∫ l, f l ∂μ) = ∫ l, g l ∂μ := by
    simpa only [A.full,setIntegral_univ] using h 0
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hg
  suffices ∀ t, MeasurableSet t → (∫ l in t, f l ∂μ) = ∫ l in t, g l ∂μ from
    fun t ht _ => this t ht
  refine MeasurableSpace.induction_on_inter A.generate A.pi ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro t hm he
    rw [setIntegral_compl hm hf,setIntegral_compl hm hg,he,ht]
  · intro u hd hm he
    rw [integral_iUnion hm hd hf.integrableOn,integral_iUnion hm hd hg.integrableOn]
    exact tsum_congr he

#print axioms XuGap.SelectedSector.Cells
#print axioms XuGap.SelectedSector.Cells.measurable
#print axioms XuGap.SelectedSector.Cells.unique
end XuGap.SelectedSector
