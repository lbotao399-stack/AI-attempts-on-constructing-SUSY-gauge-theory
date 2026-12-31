import ChargeLimit.OneFieldRestriction

/-! Diagonal inequalities restricted to an invariant subspace give the cone for those vectors. The full translation spectrum outside that subspace is immaterial. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.OneField
open Spectral
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D E : Submodule ℂ H} {R : Spectral.Rep H} {C : R.Core D}

variable [CompleteSpace H]

lemma Stable.integral [CompleteSpace E] (h : Stable R E) (f : Test) (u : E) :
    (h.restrict.smear f u:H) = R.smear f u := by
  have he := (E.subtypeL.restrictScalars ℝ).integral_comp_comm (h.restrict.integrable f u)
  exact he.symm

def NonnegativeOn (C : R.Core D) (E : Submodule ℂ H) :=
  ∀ (s : Fin 2 → ℂ) (v : D), (v:H) ∈ E →
    0 ≤ (∑ μ, spin s μ * ⟪(v:H),C.P μ v⟫_ℂ).re

omit [CompleteSpace H] in
theorem NonnegativeOn.part (hp : NonnegativeOn C E) (h : Stable R E) (i : E ≤ D)
    (s : Fin 2 → ℂ) : (restrict C h i).Nonnegative (spin s) := by
  intro v
  simp only [Spectral.Rep.Core.combine_apply,inner_sum,inner_smul_right,restricted_pair]
  exact hp s (incl i v) v.property

theorem NonnegativeOn.support (hp : NonnegativeOn C E) (h : Stable R E) (i : E ≤ D)
    (f : Test) (hf : ∀ p : Fin 4 → ℝ, 0 ≤ p 3 → 0 ≤ lorentzForm p p →
      ∫ x : X, Complex.exp (Complex.I * lorentzForm p x) * f x = 0)
    {u : H} (hu : u ∈ E.topologicalClosure) : R.smear f u = 0 := by
  letI : CompleteSpace E.topologicalClosure := E.isClosed_topologicalClosure.completeSpace_coe
  let v : E.topologicalClosure := ⟨u,hu⟩
  have hv : h.closure.restrict.smear f v = 0 :=
    ((restrict C h i).cone_iff.mpr (hp.part h i)) f (fun p hq => hf p hq.1 hq.2) v
  rw [show R.smear f u = _ from (h.closure.integral f v).symm,hv,Submodule.coe_zero]

end ChargeLimit.OneField
