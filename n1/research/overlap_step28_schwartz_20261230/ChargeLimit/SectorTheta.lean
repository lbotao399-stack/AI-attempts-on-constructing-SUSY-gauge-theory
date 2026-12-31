import ChargeLimit.SectorSource

/-! A theta angle rotates the input columns before mixing. The
normalization is the actual vacuum integral at every real angle. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}

def twist (t : ℝ) (Z : MatrixZ) : MatrixZ :=
  fun l m => phase t (charge m) * Z l m

lemma twist_entry (t : ℝ) (Z : MatrixZ) (l m : Fin k → Paper.Field) :
    entry (twist t Z) l m = phase t (total m) * entry Z l m := by
  simp only [entry,twist,Finset.prod_mul_distrib]
  simp only [phase,total,Int.cast_sum,Finset.mul_sum,Complex.exp_sum]

theorem theta (β : ℝ) (hc : IsCutoff c) (t : ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    source β c (phase t) Z l x =
      expectation β c (fun U => complete (twist t Z) U (sites l x)) := by
  rw [← unweighted,formula β hc,formula β hc]
  simp only [twist_entry,one_mul]

theorem vacuum_source (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) :
    (∫ U, f (index U) * weighted β c (fun _ => 1) U ∂gaugeMeasure (N*2)) =
      f 0 * latticeIntegral (N:=N) β c (fun _ => 1) := by
  change _ = f 0 * ∫ U, weighted β c (fun _ => 1) U ∂gaugeMeasure (N*2)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  by_cases h : weighted β c (fun _ => 1) U = 0
  · simp [h]
  change (wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U) 1 ≠ 0 at h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  have he : index U = 0 := vacuum _ _ ((wilsonFamily N β hc).regular _ (by exact_mod_cast hu)) hv
  simp only [he]

theorem theta_vacuum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    (∫ U, phase t (index U) * weighted β c (fun _ => 1) U ∂gaugeMeasure (N*2)) =
      latticeIntegral (N:=N) β c (fun _ => 1) := by
  rw [vacuum_source N β hc,phase_zero,one_mul]

end ChargeLimit.Sector
