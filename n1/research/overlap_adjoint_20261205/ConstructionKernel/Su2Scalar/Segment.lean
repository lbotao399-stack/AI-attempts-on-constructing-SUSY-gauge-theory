import Su2Scalar.Reality

/-! The homotopy begins at the fixed ordered charge matrix. Neither the sign nor the interpolation uses a deformation of the gauge configuration. -/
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

def pf (A : Op n) : ℂ := pfaffianOrdered (slotCount n) (orderedMatrix (charge * A))

def segment (A : Op n) (s : ℝ) : Op n :=
  ((1-s:ℝ):ℂ) • 1 + (s:ℂ) • A

theorem start (A : Op n) : segment A 0 = 1 := by simp [segment]

theorem finish (A : Op n) : segment A 1 = A := by simp [segment]

theorem segment_charge (A : Op n) (s : ℝ) :
    charge * segment A s = ((1-s:ℝ):ℂ) • charge + (s:ℂ) • (charge * A) := by
  rw [segment,mul_add,mul_smul_comm,mul_smul_comm,mul_one]

theorem segment_form (A : Op n) (s : ℝ) (v : Test (Slot n)) :
    form (segment A s) v = (1-s)*len v^2 + s*form A v := by
  rw [segment,form_add,form_scale,form_scale,form_one]

theorem skew_ordered {A : Op n} (h : Aᵀ = -A) : Skew (orderedMatrix A) := by
  intro i j
  exact congrFun (congrFun h ((slotOrder n).symm i)) ((slotOrder n).symm j)

variable [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ}

theorem segment_skew (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m s : ℝ) :
    (charge * segment (lifted U m) s)ᵀ = -(charge * segment (lifted U m) s) := by
  rw [segment_charge,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    full_skew h,ActualU2SpinReality.charge_transpose,smul_neg,smul_neg,neg_add]

theorem segment_fixed (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m s : ℝ) :
    (slotSwap _).fixed (charge * segment (lifted U m) s) := by
  rw [segment_charge]
  exact (slotSwap _).fixed_sum
    ((slotSwap _).fixed_smul (Complex.conj_ofReal _) (charge_fixed h))
    ((slotSwap _).fixed_smul (Complex.conj_ofReal _) (lifted_fixed h m))

theorem segment_unit (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : IsUnit (segment (lifted U m) s) := by
  apply (Fine.inverse_bound _ (by norm_num : (0:ℝ)<10000) _).1
  apply form_to_length _ (by norm_num : (0:ℝ)<10000)
  intro v
  rw [segment_form]
  linarith [mul_le_mul_of_nonneg_left (accretive h hm v) hs.1,
    mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (len v))]

end XuGap.Su2Construction.Scalar
end
