import Su2Construction.Definitions
import Su2Construction.Gauge

/-! Contacts at all masses, with a scalar spectator and on arbitrary
measurable flags. The equation has the mass used in the Pfaffian. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Finset
variable (r : FixedRegulator) (m : ℝ) (q : ActualU1FiniteSourceRequest r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (u g : SourceRow r)

theorem measured_original :
    measured r m q (fun _ => 1) Set.univ = expectation r.beta m q.degree q.rows := by
  simp only [measured,coefficient,one_mul,Measure.restrict_univ,integral_div]
  rfl

theorem massless_measured : measured r masslessTuning q c S = tested r q c S := rfl

theorem measured_residual (s : ActualU1ResidualStage)
    (Q : ActualU1FiniteSourceRequest s.reference) :
    measured s.reference s.mass Q (fun _ => 1) Set.univ = s.read Q.degree Q.rows :=
  measured_original _ _ _

theorem covered_massive_equation (hg : Covered r g) :
    Covered r (fun U => equationRow r.spacing m U (g U)) := by
  obtain ⟨G,hG,e⟩ := hg
  refine ⟨fun U => eqDual r (G U) ᵥ* majoranaExtension U m, ?_, ?_⟩
  · have hc : Continuous (fun U => eqDual r (G U)) :=
      continuous_const.smul (hG.matrix_vecMul continuous_const)
    exact hc.matrix_vecMul (majoranaExtension_continuous m)
  · intro U ha
    dsimp only
    rw [majoranaExtension_eq_actual r.beta m U (actual_slack_admitted _ _ ha),
      equation_dual,e U ha]

theorem withEquation_domain (hq : InDomain r q) (hu : Covered r u) (hg : Covered r g) :
    InDomain r (withEquation r m q u g) := by
  change ∀ j : Fin (q.degree+2), Covered r (fun U =>
    extendTest (q.rows U) (u U) (equationRow r.spacing m U (g U)) j)
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i; simp only [extendTest,Fin.addCases_left]; exact hq i
  · intro i
    simp only [extendTest,Fin.addCases_right]
    fin_cases i
    · exact hu
    · exact covered_massive_equation r m g hg

theorem weighted_continuous (hq : InDomain r q) (hc : Covered r c) :
    Continuous (fun U => c U * coefficient r m q U) := by
  obtain ⟨C,hC,e⟩ := hc
  have h := (density_continuous r m (full_covered r q hq)).div_const
    (denominator (n := r.geometry.n) r.beta m)
  refine (hC.mul h).congr ?_
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [coefficient,ha]
  · rw [e U ha]; rfl

theorem measured_integrable (hq : InDomain r q) (hc : Covered r c) :
    IntegrableOn (fun U => c U * coefficient r m q U) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact ((weighted_continuous r m q c hq hc).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

theorem contact (U : r.gaugeConfig) :
    coefficient r m (withEquation r m q u g) U =
      (eqDual r (g U) ⬝ᵥ u U) * coefficient r m q U -
      ∑ j, (eqDual r (g U) ⬝ᵥ q.rows U j) * coefficient r m (replaceSource r q u j) U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [coefficient,ha]
  simp only [coefficient,withEquation,replaceSource]
  rw [← equation_dual r m U,field_contact r.beta m U ha,mul_sub,mul_sum,sub_div,sum_div]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    ring

theorem measured_equation (hq : InDomain r q) (hc : Covered r c)
    (hu : Covered r u) (hg : Covered r g) :
    measured r m (withEquation r m q u g) c S =
      measured r m q (paired r c u g) S -
        ∑ j, measured r m (replaceSource r q u j) (paired r c (fun U => q.rows U j) g) S := by
  let T := fun j : Fin q.degree => fun U => paired r c (fun V => q.rows V j) g U *
    coefficient r m (replaceSource r q u j) U
  have hj (j : Fin q.degree) (_ : j ∈ univ) :
      Integrable (T j) ((linkMeasure r.geometry.n).restrict S) :=
    measured_integrable r m _ _ S (covered_update r u q hq hu j)
      (covered_product r c _ hc (covered_pair r _ g (hq j) hg))
  have h : IntegrableOn (fun U => paired r c u g U * coefficient r m q U)
      S (linkMeasure r.geometry.n) :=
    measured_integrable r m _ _ S hq (covered_product r c _ hc (covered_pair r _ g hu hg))
  unfold measured
  calc
    _ = ∫ U in S, paired r c u g U * coefficient r m q U - ∑ j, T j U
        ∂linkMeasure r.geometry.n := by
      apply integral_congr_ae
      filter_upwards with U
      simp only [contact,T,paired,mul_sub,mul_sum,mul_assoc]
    _ = _ := by
      rw [integral_sub h (integrable_finset_sum univ hj),integral_finset_sum univ hj]

theorem measured_isolated (h : ∀ U, gaugeDensity r.beta U ≠ 0 →
    Apart r (g U) (u U) ∧ ∀ j, Apart r (g U) (q.rows U j)) :
    measured r m (withEquation r m q u g) c S = 0 := by
  have t : (fun U => c U * coefficient r m (withEquation r m q u g) U) = 0 := by
    funext U
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [coefficient,ha]
    rw [contact,dual_support r _ _ (h U ha).1]
    have b (j : Fin q.degree) := dual_support r _ _ ((h U ha).2 j)
    simp [b]
  rw [measured,t]
  exact integral_zero _ _

end XuGap.Su2Construction
end
