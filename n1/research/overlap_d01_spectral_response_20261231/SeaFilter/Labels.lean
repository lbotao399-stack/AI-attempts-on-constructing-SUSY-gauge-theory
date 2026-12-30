import SeaFilter.Exact

/-! An exact finite table under the original measure. Take each sign difference inside its cell before taking the absolute value. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)

variable {Y : Type*} (r : SU2 × ℝ → Y)
    (hr : information r ≤ Prod.instMeasurableSpace)

def countsFor (s : ActualU1ResidualStage) (a b : Fin 3)
    {Y : Type*} (r : SU2 × ℝ → Y) (k : Y) (t : ℂ) : ℝ :=
  (productLaw s a b).real {z | r z = k ∧ polarity a b z = t}

theorem cell_sign_set (k : Y) (t : ℂ) (hr : information r ≤ Prod.instMeasurableSpace) :
    MeasurableSet {z | r z = k ∧ polarity a b z = t} :=
  (hr _ (cell_meas r k)).inter (measurableSet_eq_fun (polarity_meas a b) measurable_const)

include hs hr

theorem cell_signs (k : Y) :
    cell (productLaw s a b) (polarity a b) r k =
      ((countsFor s a b r k 1 - countsFor s a b r k (-1) : ℝ) : ℂ) := by
  haveI := product_finite hs a b
  have e : {z | r z = k}.indicator (polarity a b) =
      fun z => {z | r z = k ∧ polarity a b z = 1}.indicator (fun _ => (1:ℂ)) z -
        {z | r z = k ∧ polarity a b z = -1}.indicator (fun _ => (1:ℂ)) z := by
    funext z
    rcases two_values a b z with h|h <;> by_cases hk : r z = k <;>
      norm_num [Set.indicator,h,hk]
  have p := cell_sign_set a b r k 1 hr
  have q := cell_sign_set a b r k (-1) hr
  rw [cell,← integral_indicator (hr _ (cell_meas r k)),e,
    integral_sub ((integrable_const _).indicator p) ((integrable_const _).indicator q),
    integral_indicator p,integral_indicator q,setIntegral_const,setIntegral_const,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one,Complex.ofReal_sub]
  rfl

theorem label_total [Fintype Y] :
    recovered s x i l a b (information r) =
      ∑ k, |countsFor s a b r k 1 - countsFor s a b r k (-1)| := by
  haveI := product_finite hs a b
  rw [reduced_best hs x i l a b hr,finite_optimum hr (polarity_int hs a b),cell_price]
  simp only [cell_signs hs a b r hr,Complex.norm_real,Real.norm_eq_abs]

#print axioms XuGap.SeaFilter.countsFor
#print axioms XuGap.SeaFilter.cell_sign_set
#print axioms XuGap.SeaFilter.cell_signs
#print axioms XuGap.SeaFilter.label_total

end XuGap.SeaFilter
