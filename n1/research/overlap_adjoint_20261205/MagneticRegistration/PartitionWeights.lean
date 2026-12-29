import FittedMagneticPatch

/-!
# Exact regrouping of an absolutely convergent series into its finite set of path data
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

theorem partition_weights {E Y : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : Λ → E} (h : Summable g) (u : Λ → Y) (r : Finset Y)
    (mem : ∀ l, u l ∈ r) :
    ∑ y ∈ r, ∑' l, {d | u d = y}.indicator g l = ∑' l, g l := by
  classical
  rw [← Summable.tsum_finsetSum (f:=fun y => {d | u d = y}.indicator g)
    (s:=r) (fun y _ => h.indicator _)]
  apply tsum_congr
  intro l
  simp only [Set.indicator,Set.mem_setOf_eq]
  rw [Finset.sum_ite_eq r (u l) (fun _ => g l), if_pos (mem l)]

def RootedTerm.changeCoeff (t : RootedTerm n) (z : ℂ) : RootedTerm n :=
  { t with coeff := z }

def RootedTerm.pattern (t : RootedTerm n) := t.changeCoeff 1

omit [NeZero n] in
theorem RootedTerm.pattern_cost (t : RootedTerm n) (z : ℂ) (a : ℝ) :
    (t.changeCoeff z).cost a = ‖z‖ * t.pattern.cost a := by
  simp [RootedTerm.cost,pattern,changeCoeff]

theorem RootedTerm.pattern_read (t : RootedTerm n) (z : ℂ) (A : Config n) :
    ((t.changeCoeff z).eval A).val = z * (t.pattern.eval A).val := by
  simp [RootedTerm.eval,RowTerm.val,coefficientAt,pattern,changeCoeff,mul_assoc]

omit [NeZero n] in
theorem RootedTerm.coeff_le (t : RootedTerm n) (ha : 0 < a) :
    ‖t.coeff‖ ≤ t.cost a := by
  rw [RootedTerm.cost]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by simp) (Real.one_le_exp (by positivity)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.partition_weights
#print axioms XuGap.MagneticGrid.RootedTerm.pattern_cost
#print axioms XuGap.MagneticGrid.RootedTerm.pattern_read
#print axioms XuGap.MagneticGrid.RootedTerm.coeff_le
