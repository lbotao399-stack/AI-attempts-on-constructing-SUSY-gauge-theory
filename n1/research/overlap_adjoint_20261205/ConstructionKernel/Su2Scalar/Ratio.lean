import Su2Scalar.TraceReality

/-! Full physical finite-volume trace formula in the common closed all-link ball. The relative matrix has the subtractive sign of the geometric series. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {β : ℝ} {U V : Config (n*3)} {m M : ℝ} {Z : Links (n*3)}

def relative (U : Config (n*3)) (m : ℝ) (Z : Links (n*3)) : Op (n*3) :=
  (lifted U m)⁻¹ * (lifted U m - full m Z)

theorem relative_bound (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hz : ‖Z-actual U‖ ≤ width M) : ‖relative U m Z‖ ≤ 1/2 := by
  have hh := chart_change h hm hM (t:=0) (f:=0) le_rfl (width_pos (hm.trans hM)).le
    (by intro x μ; simp) hz
  have he : weight (slots 0) (slots 0) (full m Z) = full m Z := by
    ext i j
    simp [entry,slots]
  rw [he, norm_sub_rev] at hh
  have hi := (all_admitted h hm (lifted U m) (by simp)).2.2.1
  exact (norm_mul_le _ _).trans ((mul_le_mul hi hh (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num))

theorem lifted_real (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (slotSwap _).fixed (lifted U m) := by
  have hh := (slotSwap _).fixed_prod ((slotSwap _).fixed_star (charge_fixed h))
    (lifted_fixed h m)
  rw [← mul_assoc,charge_isometry,one_mul] at hh
  exact hh

theorem relative_real (h : U ∈ closure {W | gaugeDensity β W ≠ 0})
    (hv : V ∈ closure {W | gaugeDensity β W ≠ 0}) (hm : 0 ≤ m) :
    (slotSwap _).fixed (relative U m (actual V)) := by
  rw [relative,full_actual]
  have hu := lifted_real h m
  exact (slotSwap _).fixed_prod
    (fixed_inverse _ hu (all_admitted h hm (lifted U m) (by simp)).1)
    ((slotSwap _).fixed_sub hu (lifted_real hv m))

theorem det_ratio (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hz : ‖Z-actual U‖ ≤ width M) :
    (lifted U m).det * Complex.exp (-series (relative U m Z) 1) = (full m Z).det := by
  have hu := (all_admitted h hm (lifted U m) (by simp)).1
  rw [det_series _ (lt_of_le_of_lt (relative_bound h hm hM hz) (by norm_num)),← Matrix.det_mul,
    mul_sub,mul_one,relative,← mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mul,sub_sub_cancel]

theorem physical_series (e : Even n) (h : U ∈ closure {W | gaugeDensity β W ≠ 0})
    (hv : V ∈ closure {W | gaugeDensity β W ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hz : ‖actual V-actual U‖ ≤ width M) :
    ((vacuumLog V m - vacuumLog U m : ℝ) : ℂ) =
      -(1/2:ℂ) * series (relative U m (actual V)) 1 := by
  obtain ⟨hp,hr,hs⟩ := positive e h hm
  obtain ⟨hq,ht,hu⟩ := positive e hv hm
  have hd := det_ratio h hm hM hz
  rw [full_actual,← hs,← hu] at hd
  have hl := congrArg (fun z : ℂ => Real.log ‖z‖) hd
  dsimp only at hl
  rw [norm_mul,norm_pow,norm_pow,← hr,← ht,Complex.norm_of_nonneg hp.le,
    Complex.norm_of_nonneg hq.le,Complex.norm_exp,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_pow,Real.log_exp,Complex.neg_re] at hl
  have hh := Complex.conj_eq_iff_re.mp (fixed_log _ (relative_real h hv hm))
  have he := congrArg Complex.ofReal hl
  push_cast at he
  rw [hh] at he
  unfold vacuumLog
  push_cast
  linear_combination -he/2

end XuGap.Su2Construction.Scalar
end
