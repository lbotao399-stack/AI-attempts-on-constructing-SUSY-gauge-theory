import SeaDisk.CutQuadratic

/-! The derivation on powers of the charge bilinear simplifies after exterior relations, including after contact ordering. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y Z : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}

omit [NeZero n] in
theorem Erased.rows (f : Slot n → ℂ) (h : Erased X) : Erased (LatticeGap.row f * X) := by
  rw [LatticeGap.row,Finset.sum_mul]
  exact .sum fun i _ => by rw [smul_mul_assoc]; exact .scale _ (h.front _)

omit [NeZero n] in
theorem Erased.avg {α : Type} [Fintype α] {F : α → Obs n}
    (h : ∀ i, Erased (F i)) : Erased ((2:ℂ)⁻¹ • ∑ i, F i) :=
  .scale _ (.sum fun i _ => h i)

theorem cut_powers (i : Slot n) (k : ℕ) :
    Erased (leftCut (contact i) (bilinear n ^ k) +
      (k:ℂ) • (letter i * bilinear n ^ (k-1))) := by
  induction k with
  | zero =>
    rw [pow_zero,(cut_one _).1,Nat.cast_zero,zero_smul,add_zero]
    exact .zero
  | succ k ih =>
    rw [pow_succ',cut_quadratic,Nat.succ_sub_one,Nat.cast_succ,add_smul,one_smul]
    have a := ih.bilinear
    rw [mul_add,mul_smul_comm] at a
    cases k with
    | zero =>
      simp only [Nat.cast_zero,zero_smul,add_zero,zero_add,pow_zero,(cut_one _).1,mul_zero,
        neg_add_cancel]
      exact .zero
    | succ j =>
      have e := a.sub ((pass_letter i (bilinear n^j)).scale (↑(j+1:ℕ)))
      rw [Nat.succ_sub_one,smul_sub,← pow_succ' (bilinear n) j] at e
      convert e using 1
      abel

#print axioms SeaDisk.Erased.rows
#print axioms SeaDisk.Erased.avg
#print axioms SeaDisk.cut_powers

end SeaDisk
end
