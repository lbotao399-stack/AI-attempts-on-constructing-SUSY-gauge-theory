import PairedWords.Monomial

/-! An absolute row sum bounds changes of all partitions of a fixed marked coefficient, including numerical scalar terms. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {M ε : ℝ} {d : ℕ}

variable [Fintype I]

def coefficient (l : I → List J) (b : I → X →L[ℂ] ℂ) (A : J → Column X) (x : X) :=
  ∑ j, termValue (l j) (b j) A x

def startBound (M : ℝ) (d : ℕ) := M * (d * M^d * M)

theorem expansion_bound {A B : J → Column X} (hM : 1 ≤ M) (he : 0 ≤ ε)
    (h : ∀ j, Within M (M * ε) (A j) (B j))
    {l : I → List J} (hd : ∀ i, (l i).length ≤ d)
    {b : I → X →L[ℂ] ℂ} (hb : ∑ i, ‖b i‖ ≤ M)
    {x : X} (hx : ‖x‖ ≤ M) :
    Within (M * (M^d * M)) (startBound M d * ε)
      (coefficient l b A x) (coefficient l b B x) := by
  have hm : 0 ≤ M := by linarith
  have hl := Within.sum (M := fun j => ‖b j‖ * (M^d * M))
    (e := fun j => ‖b j‖ * (d * M^d * M * ε))
    (f := fun j => termValue (l j) (b j) A x)
    (g := fun j => termValue (l j) (b j) B x)
    Finset.univ (fun j _ => term_sensitivity hM he h (hd j) (b j) hx)
  rw [← Finset.sum_mul,← Finset.sum_mul] at hl
  apply hl.weaken (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [startBound,mul_assoc M _ ε]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

def WithExpansion (M ε : ℝ) (d : ℕ) (r s : ℂ) : Prop :=
  ∃ (X I J : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : Fintype I)
    (l : I → List J) (b : I → X →L[ℂ] ℂ) (A B : J → Column X) (x : X),
    (∀ i, (l i).length ≤ d) ∧ (∑ i, ‖b i‖ ≤ M) ∧ (∀ j, Within M (M * ε) (A j) (B j)) ∧
    ‖x‖ ≤ M ∧ r = coefficient l b A x ∧ s = coefficient l b B x

theorem WithExpansion.estimate {r s : ℂ} (h : WithExpansion M ε d r s) (hM : 1 ≤ M)
    (he : 0 ≤ ε) : Within (M * (M^d * M)) (startBound M d * ε) r s := by
  obtain ⟨X,I,J,_,_,_,l,b,A,B,x,hd,hb,ha,hx,rfl,rfl⟩ := h
  exact expansion_bound hM he ha hd hb hx

#print axioms PairedWords.coefficient
#print axioms PairedWords.startBound
#print axioms PairedWords.expansion_bound
#print axioms PairedWords.WithExpansion
#print axioms PairedWords.WithExpansion.estimate

end PairedWords
end
