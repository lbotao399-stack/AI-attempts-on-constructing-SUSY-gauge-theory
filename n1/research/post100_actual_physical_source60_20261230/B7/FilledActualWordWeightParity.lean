import LatticeGap.Fields
import Mathlib.Data.ZMod.Basic

/-! Actual `Fields` doubled engineering weight determines the spin parity.
The two definitions marked copied are verbatim the body of the exact
`LatticeDag.Exchange` 07b3086..., with no heavy Ensemble import. -/
noncomputable section
open LatticeGap
namespace LatticeGap.FilledActualWordWeightParity

def isGluino : Factor → Bool
  | (.curv _ _ _, _) => false
  | (.gluino _ _, _) => true

def RawPar (p : ZMod 2) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, (l.countP isGluino : ZMod 2) = p ∧ P = word l}

/-- Literal exact-weight raw words, including zero weight for the empty word. -/
def ExactWeight (n : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, wordWeight l = n ∧ P = word l}

theorem factor_weight_par (p : Factor) : (p.1.weight : ZMod 2) = (if isGluino p then 1 else 0) := by
  rcases p with ⟨p,c⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  cases p <;> simp [Letter.weight,isGluino,Nat.cast_add,Nat.cast_mul,h2,h3,h4]

theorem word_weight_par (l : List Factor) : (wordWeight l : ZMod 2) = (l.countP isGluino : ZMod 2) := by
  induction l with
  | nil => simp [wordWeight]
  | cons p l ih =>
    change ((p.1.weight + wordWeight l : ℕ) : ZMod 2) = _
    rw [Nat.cast_add,ih,factor_weight_par,List.countP_cons,Nat.cast_add]
    by_cases hp : isGluino p <;> simp [hp,add_comm]

theorem exactWeight_le_par (n : ℕ) : ExactWeight n ≤ RawPar (n : ZMod 2) := by
  apply Submodule.span_le.mpr
  rintro P ⟨l,hl,rfl⟩
  apply Submodule.subset_span
  exact ⟨l,by rw [← word_weight_par,hl],rfl⟩

theorem same_parity_weight_sum {n : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (f : ι → Raw) (z : ι → ℂ) (hp : ∀ i, (w i : ZMod 2) = (n : ZMod 2))
    (hf : ∀ i, f i ∈ ExactWeight (w i)) : (∑ i, z i • f i) ∈ RawPar (n : ZMod 2) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [← hp i]
  exact exactWeight_le_par (w i) (hf i)

#print axioms factor_weight_par
#print axioms word_weight_par
#print axioms exactWeight_le_par
#print axioms same_parity_weight_sum
end LatticeGap.FilledActualWordWeightParity
end
