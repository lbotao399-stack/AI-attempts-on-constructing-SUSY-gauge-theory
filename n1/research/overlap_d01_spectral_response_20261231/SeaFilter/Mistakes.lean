import SeaFilter.Positive

/-! The shortfall of a binary prediction is twice its weighted error. All event masses are unnormalised. -/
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
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)

def binary (q : Test) : Prop := ∀ z, q z = 1 ∨ q z = -1

def mistakes (s : ActualU1ResidualStage) (a b : Fin 3) (q : Test) :=
  (productLaw s a b).real {z | q z ≠ polarity a b z}

def costs (s : ActualU1ResidualStage) (a b : Fin 3) (m : MeasurableSpace (SU2 × ℝ)) : Set ℝ :=
  {r | ∃ q : Test, Measurable[m] q ∧ binary q ∧ mistakes s a b q = r}

theorem binary_unit {q : Test} (bq : binary q) (z : SU2 × ℝ) : ‖q z‖ = 1 := by
  rcases bq z with e|e <;> simp [e]

include hs

theorem evaluate_binary {q : Test} (hq : Measurable[Prod.instMeasurableSpace] q) (bq : binary q) :
    evaluate s a b q = ((amplitude s / 2 - 2 * mistakes s a b q : ℝ) : ℂ) := by
  haveI := product_finite hs a b
  let D := {z | q z ≠ polarity a b z}
  have hD : MeasurableSet D := (measurableSet_eq_fun hq (polarity_meas a b)).compl
  have eq (z : SU2 × ℝ) :
      q z * polarity a b z = 1 - D.indicator (fun _ => (2:ℂ)) z := by
    rcases bq z with e|e <;> rcases two_values a b z with t|t <;>
      norm_num [D,Set.indicator,e,t]
  unfold evaluate
  simp_rw [eq]
  rw [integral_sub (integrable_const _) ((integrable_const (2:ℂ)).indicator hD),
    integral_const,integral_indicator hD,setIntegral_const,product_mass hs,
    Complex.real_smul,Complex.real_smul,mul_one,mul_comm _ (2:ℂ)]
  unfold mistakes
  push_cast
  rfl

include hm

theorem best_prediction :
    IsLeast (costs s a b m) ((amplitude s / 2 - recovered s x i l a b m) / 2) := by
  haveI := product_finite hs a b
  have hi := polarity_int hs a b
  rw [reduced_best hs x i l a b hm]
  constructor
  · have hp := phase_meas (productLaw s a b) m (polarity a b)
    have bp := aligned_sign (productLaw s a b) m (polarity_real a b)
    refine ⟨_,hp,bp,?_⟩
    have t := evaluate_binary hs a b (hp.mono hm le_rfl) bp
    rw [evaluate,attain hm hi,Complex.ofReal_inj] at t
    linarith only [t]
  · rintro _ ⟨q,hq,bq,rfl⟩
    have t := (Complex.re_le_norm _).trans
      (upper hm hi hq (fun z => (binary_unit bq z).le))
    change (evaluate s a b q).re ≤ _ at t
    rw [evaluate_binary hs a b (hq.mono hm le_rfl) bq,Complex.ofReal_re] at t
    linarith only [t]

#print axioms XuGap.SeaFilter.binary
#print axioms XuGap.SeaFilter.mistakes
#print axioms XuGap.SeaFilter.costs
#print axioms XuGap.SeaFilter.binary_unit
#print axioms XuGap.SeaFilter.evaluate_binary
#print axioms XuGap.SeaFilter.best_prediction

end XuGap.SeaFilter
