import BoundaryWords.FreeExpansion

/-! Only words up to the finite number of fermion factors can appear before ordering. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}

def upTo (n k : ℕ) : Submodule ℂ (Obs n) :=
  Submodule.span ℂ {P | ∃ l : List (Slot n), l.length ≤ k ∧ mon l = P}

theorem degree_one (n k : ℕ) : (1:Obs n) ∈ upTo n k :=
  Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩

theorem degree_letter (i : Slot n) : FreeAlgebra.ι ℂ i ∈ upTo n 1 :=
  Submodule.subset_span ⟨[i],le_rfl,by simp [mon]⟩

theorem degree_product (p : P ∈ upTo n k) (q : Q ∈ upTo n r) :
    P * Q ∈ upTo n (k+r) := by
  have h := Submodule.mul_mem_mul p q
  unfold upTo at *
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l,a,rfl⟩, _, ⟨l',b,rfl⟩, rfl⟩
  exact ⟨l ++ l',by simpa using Nat.add_le_add a b,by simp [mon]⟩

theorem outside_degree (p : P ∈ upTo n k) {l : FreeMonoid (Slot n)} (h : k < l.toList.length) :
    coeffs P l = 0 := by
  induction p using Submodule.span_induction with
  | mem P a =>
    obtain ⟨w,hw,rfl⟩ := a
    have e : FreeMonoid.ofList w ≠ l := by
      intro e
      subst l
      rw [FreeMonoid.toList_ofList] at h
      omega
    rw [mon_coefficient,Finsupp.single_eq_of_ne e]
  | zero => simp [coeffs_zero]
  | add P Q _ _ a b => simp [coeffs_add,a,b]
  | smul c P _ a => simp [coeffs_scale,a]

theorem in_degree (p : P ∈ upTo n k) {l : FreeMonoid (Slot n)}
    (h : l ∈ (coeffs P).support) : l.toList.length ≤ k :=
  le_of_not_gt fun a => Finsupp.mem_support_iff.mp h (outside_degree p a)

#print axioms BoundaryWords.upTo
#print axioms BoundaryWords.degree_one
#print axioms BoundaryWords.degree_letter
#print axioms BoundaryWords.degree_product
#print axioms BoundaryWords.outside_degree
#print axioms BoundaryWords.in_degree

end BoundaryWords
end
