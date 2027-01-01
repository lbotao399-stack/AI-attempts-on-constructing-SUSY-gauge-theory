import TargetProductReadings.ProductRoot
import TargetProductReadings.ExactWord
import TargetProductReadings.PassBlock
import TargetProductReadings.NormalizeEmpty

/-! The pointwise product supplier can be stated entirely on the single finite-volume gauge integral. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def PhysicalTests (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (b : Factors k), Cuts b →
    Tendsto (fun n => physicalWord (R n) c l (fun i => b i)) atTop
      (𝓝 (target G j l (Boundary.tensor b)))

theorem reading_eq (h : Admissible c R) (l : Fin k → Paper.Field)
    {b : Factors k} (hb : Cuts b) :
    (fun n => physicalWord (R n) c l (fun i => b i)) =ᶠ[atTop]
    (fun n => (R n).form c l (Boundary.tensor b)) := by
  obtain ⟨D,hD,H⟩ := hb
  filter_upwards [h.unchanged l (f := fun i => b i) (H.compact hD)] with n hn
  rw [physicalWord,hn,tensor_expectation _ h.cutoff]

theorem product_iff_physical (h : Admissible c R) :
    ProductTests G j c R ↔ PhysicalTests G j c R := by
  constructor
  · exact fun p _ l _ hb => (p _ l _ hb).congr' (reading_eq h l hb).symm
  · exact fun p _ l _ hb => (p _ l _ hb).congr' (reading_eq h l hb)

end
end TargetReconstruction.UniformOrder
