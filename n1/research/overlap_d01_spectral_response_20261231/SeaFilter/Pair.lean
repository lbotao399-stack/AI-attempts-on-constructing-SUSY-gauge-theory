import SeaFilter.Haar

/-! Separate the original signed two-row law into its height marginal and the Haar entry. -/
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

open scoped ENNReal

def evaluate (s : ActualU1ResidualStage) (a b : Fin 3) (φ : Test) : ℂ :=
  ∫ z, φ z * polarity a b z ∂productLaw s a b

include hs

theorem polarity_int : Integrable (polarity a b) (productLaw s a b) := by
  haveI := product_finite hs a b
  exact (integrable_const (1:ℝ)).mono' (polarity_meas a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (polarity_unit a b z).le)

variable {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1)
include hφ bφ

theorem evaluate_eq :
    evaluate s a b φ =
      ∫ u, (channel a b u : ℂ) * common s (fun c => φ (u,c)) ∂gaugeHaar := by
  haveI := coloured_finite a b
  haveI := finite_law hs
  have hi : Integrable (fun z => φ z * polarity a b z) ((coloured a b).prod (law s)) :=
    (polarity_int hs a b).bdd_mul' hφ.aestronglyMeasurable (Filter.Eventually.of_forall bφ)
  have hm : Measurable (fun u => ENNReal.ofReal |channel a b u|) :=
    (channel_cont a b).abs.measurable.ennreal_ofReal
  rw [evaluate,productLaw,integral_prod _ hi,coloured,integral_withDensity_eq_integral_toReal_smul
    hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with u
  have hv : Measurable (fun c => φ (u,c)) := hφ.comp (measurable_const.prodMk measurable_id)
  simp only [polarity,integral_mul_const,ENNReal.toReal_ofReal (abs_nonneg _),Complex.real_smul,
    represent_common hs hv (fun _ => bφ _)]
  rw [mul_left_comm,← Complex.ofReal_mul,colour_sign,mul_comm]

theorem joint_formula :
    -(coefficient (s:=s) x i l * value s (readRow s (advance x i,otherSpin i l,b))
      (pairedFamily s (readRow s (x,l,a))) (φ ∘ jointReport (.edge x i))) =
      evaluate s a b φ := by
  rw [raw_reduction hs (.edge x i) (otherSpin i l) l a b
    (edge_open s.reference.geometry.lower x i) hφ bφ,
    evaluate_eq hs a b hφ bφ,← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  have hv : Measurable (fun c => φ (u,c)) := hφ.comp (measurable_const.prodMk measurable_id)
  rw [← common_hit hs hv (fun _ => bφ _) x i l a]
  unfold hit hold
  ring

#print axioms XuGap.SeaFilter.evaluate
#print axioms XuGap.SeaFilter.polarity_int
#print axioms XuGap.SeaFilter.evaluate_eq
#print axioms XuGap.SeaFilter.joint_formula

end XuGap.SeaFilter
