import TargetContactJets.Calculus

/-! Recover the full lower-degree numerical side before imposing the simultaneous equations. Negative and half-integral budgets are allowed via the floor. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
theorem jet_sum (h : ℤ) [DecidableEq ι] (A : Finset ι) (f : ι → Chart m → ℂ)
    (u : ∀ i ∈ A, ContDiff ℝ ∞ (f i)) (p : Chart m) :
    jet h (fun q => ∑ i ∈ A, f i q) p = ∑ i ∈ A, jet h (f i) p := by
  induction A using Finset.induction_on with
  | empty => simp [jet_zero]
  | @insert i A w ih =>
    have a := u i (Finset.mem_insert_self _ _)
    have v := fun j hj => u j (Finset.mem_insert_of_mem hj)
    have t : ContDiff ℝ ∞ (fun p => ∑ j ∈ A, f j p) := ContDiff.sum v
    simp only [Finset.sum_insert w]
    rw [jet_add h a t,ih v]

theorem capture {k : ℕ} {P : Chart m → ℂ} (w : RegularFactor k P)
    {h : ℤ} (t : (k:ℤ) ≤ h) (p : Chart m) : jet h P p = P p := by
  rw [along h w.1]
  have e : P ∘ ray p = fun s => P p * monomial k s := funext fun s => w.2 s p
  rw [e,through,Finset.sum_eq_single k]
  · rw [scalar _ _ (monomial_regular k k)]
    simp [coefficient,monomial_at_zero,Nat.factorial_ne_zero]
  · intro j _ r
    rw [scalar _ _ (monomial_regular k j)]
    simp [coefficient,monomial_at_zero,r]
  · intro x
    rw [Finset.mem_range] at x
    omega

def Numerical (h : ℤ) (B : Chart m → ℂ) : Prop :=
  ∃ F : ℕ → Chart m → ℂ, (∀ i, RegularFactor i (F i)) ∧
    ∀ p, B p = through h fun i => F i p

theorem numerical_value {h : ℤ} {B : Chart m → ℂ} (e : Numerical h B) :
    ContDiff ℝ ∞ B ∧ ∀ p, jet h B p = B p := by
  obtain ⟨F,f,b⟩ := e
  rw [funext b]
  unfold through
  refine ⟨ContDiff.sum fun i _ => (f i).1,?_⟩
  intro p
  rw [jet_sum h _ F (fun i _ => (f i).1)]
  exact Finset.sum_congr rfl fun i hi =>
    capture (f i) (by rw [Finset.mem_range] at hi; omega) p

end
end TargetContactJets

#print axioms TargetContactJets.jet_sum
#print axioms TargetContactJets.capture
#print axioms TargetContactJets.Numerical
#print axioms TargetContactJets.numerical_value
