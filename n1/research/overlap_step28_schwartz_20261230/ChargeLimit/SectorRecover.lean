import ChargeLimit.SectorFourier

/-! Recover the restricted numerator with its original denominator.
Angles and mixing matrices are independent of sites and of the test. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap

theorem recover (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) :
    correlation N a β c (pick j) Z l g =
      extract k j (fun t => hierarchy N a β c (twist t Z) l g) := by
  simp_rw [← theta_sum N a β hc,smear N a β hc,mul_assoc]
  exact (extract_sum total (fun m => entry Z l m * hierarchy N a β c 1 m g)
    hj total_abs).symm

theorem ordered_recover (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) {g : 𝓢(Points k,ℂ)} (hg : TimeOrdered g)
    {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) :
    correlation N a β c (pick j) Z l g =
      extract k j (fun t => latticeCorrelation (N:=N) a β c (twist t Z) l g) := by
  simp only [recover N a β hc Z l g hj,Contact.ordered _ _ _ _ _ hg]

theorem outside (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) {j : ℤ} (hj : 2*(k:ℤ) < |j|) :
    correlation N a β c (pick j) Z l g = 0 := by
  rw [smear N a β hc]
  refine Finset.sum_eq_zero fun m _ => ?_
  have he : total m ≠ j := fun h => not_le_of_gt hj (h ▸ total_abs m)
  simp [pick,he]

end ChargeLimit.Sector
