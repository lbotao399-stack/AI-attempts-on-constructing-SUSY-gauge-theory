import KernelJets.Scalar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Reciprocal, inverse square root and complex exponential at the arguments of the exact density ratio. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}

theorem reciprocal {f : E → ℝ} (hd : 0 ≤ D) (hf : priced K u D 1 f)
    (eq : f u = 1) (pos : ∀ w, 0 < f w) :
    priced K u (expense K (fun y : ℝ => y⁻¹) 1 * D) 1 (fun a => (f a)⁻¹) := by
  have h : ContDiffOn ℝ K (fun y : ℝ => y⁻¹) (Set.Ioi 0) :=
    contDiffOn_id.inv (fun y hy => ne_of_gt hy)
  exact compose isOpen_Ioi h (by simp) hd f eq pos hf.1
    (fun i _ hi => by simpa using hf.2 i hi)

theorem root {f : E → ℝ} (hd : 0 ≤ D) (hf : priced K u D 1 f)
    (eq : f u = 1) (pos : ∀ w, 0 < f w) :
    priced K u (expense K (fun y : ℝ => (Real.sqrt y)⁻¹) 1 * D) 1
      (fun a => (Real.sqrt (f a))⁻¹) := by
  have h : ContDiffOn ℝ K (fun y : ℝ => (Real.sqrt y)⁻¹) (Set.Ioi 0) :=
    (contDiffOn_id.sqrt (fun y hy => ne_of_gt hy)).inv
      (fun y hy => (Real.sqrt_pos.mpr hy).ne')
  exact compose isOpen_Ioi h (by simp) hd f eq pos hf.1
    (fun i _ hi => by simpa using hf.2 i hi)

theorem exponential {f : E → ℂ} (hd : 0 ≤ D) (hf : ContDiff ℝ K f)
    (eq : f u = 0) (b : ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f u‖ ≤ D^i) :
    priced K u (expense K Complex.exp 0 * D) 1 (fun a => Complex.exp (f a)) :=
  compose isOpen_univ Complex.contDiff_exp.contDiffOn (by simp) hd f eq
    (fun _ => Set.mem_univ _) hf b

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.reciprocal
#print axioms XuGap.KernelJets.root
#print axioms XuGap.KernelJets.exponential
