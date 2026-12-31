import ChargeLimit.SectorDensity

/-! Signed gauge integration with an arbitrary source coupled to
the index. Measurability follows from the finite expansion, without
an assumption on the source away from the active integers. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}

def source (β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :=
  (∫ U, f (index U) * density β c Z l x U ∂gaugeMeasure (N*2)) /
    latticeIntegral (N:=N) β c (fun _ => 1)

lemma integrable (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    Integrable (fun U => f (index U) * density β c Z l x U) (gaugeMeasure (N*2)) := by
  simp_rw [weighted_sum hc]
  exact integrable_finsetSum _ fun m _ =>
    ((words_integrable β hc 1 (sites m x)).2).const_mul _

theorem formula (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    source β c f Z l x = ∑ m, (f (total m) * entry Z l m) *
      expectation β c (fun U => complete 1 U (sites m x)) := by
  rw [source]
  simp_rw [weighted_sum hc]
  have hi (m : Fin k → Paper.Field) : Integrable
      (fun U => (f (total m) * entry Z l m) * density β c 1 m x U) (gaugeMeasure (N*2)) :=
    ((words_integrable β hc 1 (sites m x)).2).const_mul _
  rw [integral_finsetSum _ (fun m _ => hi m),Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul,mul_div_assoc]
  rfl

theorem unweighted (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) :
    source β c (fun _ => 1) Z l x = expectation β c (fun U => complete Z U (sites l x)) := by
  simp only [source,one_mul]
  rfl

theorem pure (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    source β c f 1 l x = f (total l) *
      expectation β c (fun U => complete 1 U (sites l x)) := by
  have he (U : GaugeField (N*2)) : f (index U) * density β c 1 l x U =
      f (total l) * density β c 1 l x U := by
    by_cases h : density β c 1 l x U = 0
    · rw [h,mul_zero,mul_zero]
    rw [pure_support hc h]
  simp_rw [source,he]
  rw [integral_const_mul,mul_div_assoc]
  rfl

end ChargeLimit.Sector
