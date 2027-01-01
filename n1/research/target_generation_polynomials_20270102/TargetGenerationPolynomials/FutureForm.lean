import TargetGenerationPolynomials.TwoSides

/-! Use the real Gram form on forward words. Off this domain the value is set to zero solely to define a total function on lists. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate SchwartzMap ContDiff
variable {V : Type} {W : Word V → ℂ}
variable [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {u v : Word V}
  {A : ℕ → Set V}
def value (W : Word V → ℂ) (θ : Word V → Word V) (z : SumOf V) (_ _ : ℕ) : ℝ := by
  classical
  exact if ∀ t ∈ z, future t.2 then
    (TargetGenerationWords.form W θ (fun i => (z.get i).2) (fun i => (z.get i).1)).re
    else 0

theorem push_value (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : Words.SmearedLaws W) {f : V → V} (h : ∀ x, f x - x ∈ invisible a)
    (z : SumOf V) :
    value W (thetaPlus o) z = value W (thetaPlus o) (push f z) := by
  classical
  have e : (∀ t ∈ push f z, future t.2) ↔ ∀ t ∈ z, future t.2 := by
    simp only [push,List.forall_mem_map,same_future]
  funext m n
  unfold value
  by_cases b : ∀ t ∈ z, future t.2
  · rw [if_pos b,if_pos (e.mpr b)]
    have len : z.length = (push f z).length := by simp [push]
    apply congrArg Complex.re
    unfold TargetGenerationWords.form
    refine Fintype.sum_equiv (finCongr len) _ _ fun i => ?_
    refine Fintype.sum_equiv (finCongr len) _ _ fun j => ?_
    rw [← two_sides per lim a h h (b _ (z.get_mem i)) (b _ (z.get_mem j))]
    simp only [push,List.get_eq_getElem,List.getElem_map]
    rfl
  · rw [if_neg b,if_neg (mt e.mp b)]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.value
#print axioms TargetGenerationPolynomials.push_value
