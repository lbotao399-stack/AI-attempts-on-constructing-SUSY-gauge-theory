import Su2Quartic.Law

/-! Use zero on absent gauge weight. Every entry of the full retained skew form is bounded and measurable on the whole space. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

open Classical in
def responseMatrix (β m : ℝ) (U : Config (n*3)) : Op n :=
  if gaugeDensity β U ≠ 0 then reduced (majoranaMatrix U m) (mean U) else 0

theorem active {U : Config (n*3)} (hg : gaugeDensity β U ≠ 0) :
    U ∈ closure {V | gaugeDensity β V ≠ 0} := subset_closure hg

theorem response_skew (β m : ℝ) (U : Config (n*3)) :
    (responseMatrix β m U)ᵀ = -responseMatrix β m U := by
  unfold responseMatrix
  split
  next h => exact reduced_skew _ _ (physical_skew_closed (active h) _)
  simp

theorem response_norm (β : ℝ) (hm : 0 ≤ m) (U : Config (n*3)) :
    ‖responseMatrix β m U‖ ≤ 30003 := by
  unfold responseMatrix
  split
  next h => exact reduced_bound (active h) hm
  norm_num

theorem measurable_entry (β : ℝ) (hm : 0 ≤ m) (i j : Slot n) :
    Measurable fun U : Config (n*3) => responseMatrix β m U i j := by
  classical
  obtain ⟨A,ha,h⟩ := overlap_representative (n:=n*3) β
  let D := fun U => (m:ℂ) • (1:Op (n*3)) + ((1-m:ℝ):ℂ) • A U + (average U)ᴴ * average U
  have hd : Continuous D := (continuous_const.add
    (continuous_const.smul ha)).add ((average_continuous n).matrix_conjTranspose.matrix_mul (average_continuous n))
  let J := fun U => (average U * (D U).adjugate * (average U)ᵀ)
  have hj : Continuous J := ((average_continuous n).matrix_mul hd.matrix_adjugate).matrix_mul
    (average_continuous n).matrix_transpose
  have hc : Continuous (fun U => (precision n * J U) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_const.mul hj))
  have he : (fun U : Config (n*3) => responseMatrix β m U i j) = fun U =>
      if gaugeDensity β U ≠ 0 then precision n i j - (D U).det⁻¹ * (precision n * J U) i j else 0 := by
    funext V
    unfold responseMatrix
    split
    next hg =>
      have hv : Fine.lifted V m = D V := by
        simp only [Fine.lifted,D,h V hg,massive]
      rw [reduced_physical (active hg) hm,hv,Matrix.inv_def,Ring.inverse_eq_inv,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
        Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    rfl
  rw [he]
  exact Measurable.ite (isOpen_ne_fun (gaugeDensity_continuous β) continuous_const).measurableSet
    (measurable_const.sub (hd.matrix_det.measurable.inv.mul hc.measurable)) measurable_const

theorem entry_bounded (β : ℝ) (hm : 0 ≤ m) (i j : Slot n) :
    Block.Bounded (n*3) (fun U => responseMatrix β m U i j) :=
  ⟨measurable_entry β hm i j,30003,by norm_num,
    fun U => (entry_bound _ _ _).trans (response_norm β hm U)⟩

end XuGap.Su2Construction.Quartic
end
