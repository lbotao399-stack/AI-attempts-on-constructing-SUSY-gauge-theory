import Su2Scalar.Density
import Su2Block.Centered

/-! Only the same-mesh flat constant is removed. It and the exact Gaussian divisor are retained, also on zero-weight fibers. -/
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

variable [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ}

theorem reassemble (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    pf (lifted (1:Config (n*3)) m) * (Real.exp (vacuumLog U m) : ℂ) = pf (lifted U m) := by
  obtain ⟨hp,hr,-⟩ := positive e h hm
  obtain ⟨hf,hs,-⟩ := positive e (flat_support (n*3) β) hm
  rw [vacuumLog,Real.exp_sub,Real.exp_log hp,Real.exp_log hf,Complex.ofReal_div,hr,
    ← hs,Complex.ofReal_re,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hf.ne')]

theorem normalized_factor (e : Even n) (hm : 0 ≤ m) (U : Config (n*3)) (β : ℝ) (w : ℂ) :
    (gaugeDensity β U:ℂ) * (3:ℂ)⁻¹^(6*n^4) *
      (pf (lifted (1:Config (n*3)) m) * (Real.exp (vacuumLog U m):ℂ)) * w =
    (gaugeDensity β U:ℂ) * pf (lifted U m) * w / gaussian n 3 1 := by
  by_cases hg : gaugeDensity β U = 0
  · simp [hg]
  rw [reassemble e (subset_closure (show U ∈ {V | gaugeDensity β V ≠ 0} from hg)) hm,
    gaussian_empty e (by norm_num),Complex.ofReal_ofNat,inv_pow,div_eq_mul_inv]
  ring

theorem normalize_noise (e : Even n) (p : Bra (Slot n)) :
    (3:ℂ)⁻¹^(6*n^4) * gaussian n 3 p = empty n (wick n (-(1/3:ℂ)) p) := by
  simpa only [Complex.ofReal_ofNat,one_div] using gaussian_wick e (by norm_num : (0:ℝ)<3) p

end XuGap.Su2Construction.Scalar
end
