import PartitionWeights

/-!
# Sum only the scalar coefficients of terms with identical paths, slots and radius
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

def pathPart (v : Λ → RootedTerm n) (p : RootedTerm n) :=
  {l | (v l).pattern = p}

def collectPath (v : Λ → RootedTerm n) (p : RootedTerm n) :=
  p.changeCoeff (∑' l, (pathPart v p).indicator (fun d => (v d).coeff) l)

omit [NeZero n] in
theorem path_cost {v : Λ → RootedTerm n} (h : Summable fun l => (v l).cost a)
    (ha : 0 < a) (p : RootedTerm n) :
    (collectPath v p).cost a ≤ ∑' l,
      (pathPart v p).indicator (fun d => (v d).cost a) l := by
  have e : Summable (fun l => ‖(v l).coeff‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => (v l).coeff_le ha) h
  have f := (e.of_norm.indicator (pathPart v p)).norm
  rw [collectPath,RootedTerm.pattern_cost]
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm f) (rooted_nonneg _ _)).trans_eq ?_
  rw [← tsum_mul_right]
  apply tsum_congr
  intro l
  by_cases hl : l ∈ pathPart v p
  · rw [Set.indicator_of_mem hl,Set.indicator_of_mem hl]
    change (v l).pattern = p at hl
    subst p
    exact ((v l).pattern_cost (v l).coeff a).symm
  rw [Set.indicator_of_not_mem hl,Set.indicator_of_not_mem hl,norm_zero,zero_mul]

theorem path_read (v : Λ → RootedTerm n) (p : RootedTerm n) (A : Config n) :
    ((collectPath v p).eval A).val =
      ∑' l, (pathPart v p).indicator (fun d => ((v d).eval A).val) l := by
  rw [collectPath,RootedTerm.pattern_read,← tsum_mul_right]
  apply tsum_congr
  intro l
  by_cases hl : l ∈ pathPart v p
  · rw [Set.indicator_of_mem hl,Set.indicator_of_mem hl]
    change (v l).pattern = p at hl
    subst p
    exact ((v l).pattern_read (v l).coeff A).symm
  rw [Set.indicator_of_not_mem hl,Set.indicator_of_not_mem hl,zero_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.path_cost
#print axioms XuGap.MagneticGrid.path_read
