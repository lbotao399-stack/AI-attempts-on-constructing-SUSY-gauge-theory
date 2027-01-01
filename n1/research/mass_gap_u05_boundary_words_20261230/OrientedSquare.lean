import BoundaryWords.FrameCharge

/-! The binomial orientation gives the exact determinant square, including the possibly singular sharp endpoint. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}

theorem oriented_square_pos (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) : (vacuum U m)^2 = (massive U m).det := by
  have e := congrArg Matrix.det (frame_square h p b)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at e
  have v := frame_orientation he h p b
  rw [show (orderedMatrix (frame U m)).det = (frame U m).det from
    Matrix.det_reindex_self (slotOrder n) _] at v
  have u : (frame U m).det ≠ 0 := left_ne_zero_of_mul_eq_one v
  apply mul_left_cancel₀ (mul_ne_zero u u)
  rw [e,pow_two,mul_mul_mul_comm,v,one_mul]

theorem oriented_square (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (b : m ≤ 1) : (vacuum U m)^2 = (massive U m).det := by
  rcases p.eq_or_lt with rfl|p
  · have f : Continuous (fun t : ℝ => (vacuum U t)^2) := (vacuum_mass_continuous U).pow _
    have g : Continuous (fun t : ℝ => (massive U t).det) := by
      apply Continuous.matrix_det
      unfold massive
      fun_prop
    have e : (fun t : ℝ => (vacuum U t)^2) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => (massive U t).det) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with t ht hb
      exact oriented_square_pos he h ht (le_of_lt hb)
    exact tendsto_nhds_unique ((f.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).congr' e)
      g.continuousWithinAt
  · exact oriented_square_pos he h p b

#print axioms BoundaryWords.oriented_square_pos
#print axioms BoundaryWords.oriented_square

end BoundaryWords
end
