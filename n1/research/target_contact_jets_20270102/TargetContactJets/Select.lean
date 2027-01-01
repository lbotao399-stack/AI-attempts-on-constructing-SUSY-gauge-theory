import TargetContactJets.Extension

/-! A single extension evaluates all integrable linear combinations of the complex coordinates. All degrees use the same values. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {Ω : Type*} (E : (Ω → ℂ) →ₗ[ℂ] ℂ)
def selected (W : Ω → Functions d) : Data d := fun j => E (fun x => read (W x) j)

theorem finite (A : Finset ι) (f : ι → Ω → ℂ) :
    E (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, E (f i) := by
  rw [← map_sum]
  exact congrArg E (funext fun _ => (Finset.sum_apply _ _ _).symm)

theorem multiply (z : ℂ) (f : Ω → ℂ) :
    E (fun x => z * f x) = z * E f := map_smul E z f

theorem apply_block (W : Ω → Functions d) (i : ι) (k : ℕ) (p : Chart (4*d i)) :
    block (selected E W) i k p = E (fun x => block (read (W x)) i k p) := by
  unfold block
  rw [finite E Finset.univ (fun a x => productAt p a * read (W x) ⟨i,k,a⟩)]
  exact Finset.sum_congr rfl fun a _ => (multiply E _ _).symm

theorem apply_cut (W : Ω → Functions d) (i : ι) (h : ℤ) (p : Chart (4*d i)) :
    cut (selected E W) i h p = E (fun x => jet h (W x i) p) := by
  simp only [← read_cut,cut,through]
  rw [finite E _ (fun k x => block (read (W x)) i k p)]
  exact Finset.sum_congr rfl fun k _ => apply_block E W i k p

def Centered [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → Functions d) : Prop :=
  ∀ i, d i = 0 → Integrable (fun x => W x i 0) μ ∧ (∫ x, W x i 0 ∂μ) = 0

def NoSingleton (u : Data d) := ∀ j, d j.1 = 0 → u j = 0

theorem selected_singletons [MeasurableSpace Ω] {μ : Measure Ω} (h : Evaluates μ E)
    {W : Ω → Functions d} (w : Centered μ W) : NoSingleton (selected E W) := by
  intro j v
  unfold selected
  simp only [singleton_value _ _ v]
  exact (h.1 _ (w _ v).1).trans (w _ v).2

end
end TargetContactJets

#print axioms TargetContactJets.selected
#print axioms TargetContactJets.finite
#print axioms TargetContactJets.multiply
#print axioms TargetContactJets.apply_block
#print axioms TargetContactJets.apply_cut
#print axioms TargetContactJets.Centered
#print axioms TargetContactJets.NoSingleton
#print axioms TargetContactJets.selected_singletons
