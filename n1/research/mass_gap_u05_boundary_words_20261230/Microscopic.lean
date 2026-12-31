import LatticeGap.Checks.Dim
import LatticeDag.OneMap
import BoundaryWords.RawWords

/-! The finite lists of elementary words and sampled derivatives follow from the dimension rule of an actual renormalization. -/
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
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}

def allowed (r : ℕ) := (words_finite r).toFinset

def derivatives (r : ℕ) := (List.finite_length_le (Fin 4) r).toFinset

theorem expand_raw (P : Raw) (p : P ∈ rawDim r) :
    P = ∑ l ∈ allowed r, coeffL l P • word l := by
  induction p using Submodule.span_induction with
  | zero => simp
  | add P Q _ _ a b =>
    simp only [map_add,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) a b
  | smul c P _ a =>
    simp only [map_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum]
    exact congrArg (c • ·) a
  | mem P e =>
    obtain ⟨l,_,h,rfl⟩ := e
    have a : l ∈ allowed r := (Set.Finite.mem_toFinset _).mpr h
    have g (l' : List Factor) : coeffL l' (word l) = if l = l' then 1 else 0 :=
      coeff_word l' l
    simp only [g,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,if_pos a]

theorem raw_zero {P : Raw} (p : P ∈ rawDim 0) : P = 0 := by
  induction p using Submodule.span_induction with
  | mem P e =>
    obtain ⟨l,hl,h,_⟩ := e
    exact (hl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((length_le_weight l).trans h)))).elim
  | zero => rfl
  | add _ _ _ _ a b => rw [a,b,add_zero]
  | smul _ _ _ a => rw [a,smul_zero]

theorem sampled_orders (R : Renormalization tr) (h : V ∈ Label.dim r) (i N : ℕ) :
    (R.ren i N V).support ⊆ derivatives r := by
  intro γ g
  refine (Set.Finite.mem_toFinset _).mpr ?_
  change γ.length ≤ r
  by_contra e
  have t : R.ren i N V γ ∈ rawDim (r-2*γ.length) := (R.ren_dim i N r V h γ).1
  rw [show r-2*γ.length = 0 by omega] at t
  exact Finsupp.mem_support_iff.mp g (raw_zero t)

#print axioms BoundaryWords.allowed
#print axioms BoundaryWords.derivatives
#print axioms BoundaryWords.expand_raw
#print axioms BoundaryWords.raw_zero
#print axioms BoundaryWords.sampled_orders

end BoundaryWords
end
