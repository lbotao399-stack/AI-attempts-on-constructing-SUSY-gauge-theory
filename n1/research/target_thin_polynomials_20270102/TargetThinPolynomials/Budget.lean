import TargetThinAnnihilator.Polynomial

/-! A uniform coefficient bound uses one list of raw words for all link fields at a grid. Terms may be repeated and their coefficients may depend on every link. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
def costs (q : ℕ) (B : ℝ) (A : Observable N) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → List (Component N)) (b : ι → ℝ),
    (∀ i, (p i).length ≤ q) ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ B ∧
      ∀ U, ∃ u : ι → ℂ, (∀ i, ‖u i‖ ≤ b i) ∧ A U = ∑ i, u i • word (p i)

theorem costs.nonneg (h : costs q B A) : 0 ≤ B := by
  obtain ⟨ι,f,p,b,_,hb,hs,_⟩ := h
  exact (Finset.sum_nonneg fun i _ => hb i).trans hs

theorem costs.weaken (h : costs q B A) (hq : q ≤ q') (hb : B ≤ B') :
    costs q' B' A := by
  obtain ⟨ι,f,p,b,hp,hn,hs,ha⟩ := h
  exact ⟨ι,f,p,b,fun i => (hp i).trans hq,hn,hs.trans hb,ha⟩

theorem costs.atom (p : List (Component N)) (u : Links N → ℂ) (h : ∀ U, ‖u U‖ ≤ B) :
    costs p.length B (fun U => u U • word p) := by
  refine ⟨Unit,inferInstance,fun _ => p,fun _ => B,fun _ => le_rfl,?_,by simp,?_⟩
  · intro _
    exact (norm_nonneg (u (fun _ => 1))).trans (h _)
  · intro U
    exact ⟨fun _ => u U,fun _ => h U,by simp⟩

theorem costs.apply (h : costs q B A) (β : ℝ) (c : SU2 → ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → List (Component N)) (b : ι → ℝ),
      (∀ i ∈ Finset.univ, (p i).length ≤ q) ∧
      (∀ i ∈ Finset.univ, 0 ≤ b i) ∧ (∑ i, b i) ≤ B ∧
      represents Finset.univ p b β c A := by
  obtain ⟨ι,f,p,b,hp,hn,hs,ha⟩ := h
  refine ⟨ι,f,p,b,fun i _ => hp i,fun i _ => hn i,hs,?_⟩
  intro U _
  obtain ⟨u,hu,hU⟩ := ha U
  exact ⟨u,fun i _ => hu i,hU⟩

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.costs
#print axioms TargetThinPolynomials.costs.nonneg
#print axioms TargetThinPolynomials.costs.weaken
#print axioms TargetThinPolynomials.costs.atom
#print axioms TargetThinPolynomials.costs.apply
