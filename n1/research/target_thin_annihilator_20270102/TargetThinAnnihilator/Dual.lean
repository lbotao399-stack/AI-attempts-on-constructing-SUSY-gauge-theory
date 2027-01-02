import TargetThinAnnihilator.Faithful

/-! All linear functionals are realized by ordinary right spectators with the fixed original Gaussian. The spectrum may contain zero modes. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
def pair (M : Matrix (Component N) (Component N) ℂ) (W : Grassmann N) :
    Grassmann N →ₗ[ℂ] ℂ :=
  (berezinOn.comp (LinearMap.mulLeft ℂ (gaussianOn M))).comp (LinearMap.mulRight ℂ W)

theorem pair_apply (M : Matrix (Component N) (Component N) ℂ) (W A : Grassmann N) :
    pair M W A = berezinOn (gaussianOn M * (A * W)) := rfl

theorem dual (M : Matrix (Component N) (Component N) ℂ)
    (f : Grassmann N →ₗ[ℂ] ℂ) : ∃ W, pair M W = f := by
  refine ⟨TargetReconstruction.gluinoParity (gaussianOn (-M) * weightOf f), ?_⟩
  apply LinearMap.ext
  intro A
  have e : gaussianOn M * gaussianOn (-M) = 1 := by simpa only [neg_neg] using untwist (-M)
  rw [pair_apply, ← TargetThinGluino.rotate, ← mul_assoc, ← mul_assoc, e, one_mul, ← weightOf_spec]

theorem in_span (M : Matrix (Component N) (Component N) ℂ) (H : Submodule ℂ (Grassmann N))
    (A : Grassmann N) : A ∈ H ↔
    ∀ W, (∀ Y ∈ H, pair M W Y = 0) → pair M W A = 0 := by
  refine ⟨fun ha _ h => h _ ha, ?_⟩
  intro h
  by_contra hn
  obtain ⟨f,hf,hH⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨W,rfl⟩ := dual M f
  exact hf (h W (fun _ hy => hH hy))

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.pair
#print axioms TargetThinAnnihilator.pair_apply
#print axioms TargetThinAnnihilator.dual
#print axioms TargetThinAnnihilator.in_span
