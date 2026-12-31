import SeaFour.Reserve

/-! Count exactly the zero directions in any admissible withdrawal. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
open Polynomial

def debit (s : ℝ) : ℕ := if s = 0 then 2 else 0

theorem as_polynomial {S : Finset (Slot n)} (w : Withdraw U c d S) :
    (∏ i ∈ S, parcel (energyEigen U i)) = parcel (c^2) ^ 2 * parcel (d^2) ^ 2 := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Complex.ofReal_injective.comp grid_injective)).mono
  rintro _ ⟨i,rfl⟩
  change eval (grid i : ℂ) _ = eval (grid i : ℂ) _
  rw [eval_prod,eval_mul,eval_pow,eval_pow,parcel_real,parcel_real,
    ← cost_eq,← cost_eq,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← w (grid i),Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => parcel_real _ _

theorem exact_debit {S : Finset (Slot n)} (w : Withdraw U c d S) :
    (S.filter fun i => energyEigen U i = 0).card = debit c + debit d := by
  have e := congrArg (rootMultiplicity (0:ℂ)) (as_polynomial w)
  rw [order_prod,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (parcel_ne _))
    (pow_ne_zero _ (parcel_ne _))),order_power _ _ (parcel_ne _),order_power _ _ (parcel_ne _)] at e
  simp_rw [order_zero] at e
  simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,sq_eq_zero_iff] at e
  unfold debit
  omega

#print axioms XuGap.SeaFour.debit
#print axioms XuGap.SeaFour.as_polynomial
#print axioms XuGap.SeaFour.exact_debit

end XuGap.SeaFour
