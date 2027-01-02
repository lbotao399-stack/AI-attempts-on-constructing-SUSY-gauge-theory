import n1.research.u07_literal_observer_mass_20270102.ActualTiltBall
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Original physical positive sea, literal deterministic face roster and
all-row MovingActual event. Finite source binding only. -/
noncomputable section
open scoped Matrix BigOperators ENNReal
open Finset MeasureTheory
namespace U07ActualTiltSource
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

def physicalMassWeight (β m : ℝ) (U : Config n) : ℝ :=
  gaugeDensity β U * (vacuum U m).re

def physicalMassZ (β m : ℝ) : ℝ :=
  (denominator (n:=n) β m).re

omit [NeZero n] in
theorem actual_links_probability : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

open scoped Matrix.Norms.L2Operator in
theorem actual_weightedVacuum_continuous (β m : ℝ)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    Continuous (fun U : Config n => (gaugeDensity β U:ℂ) * vacuum U m) := by
  simpa only [fieldWord_empty] using actual_weighted_constantWord_continuous (n:=n) β m 0
    (fun j : Fin 0 => Fin.elim0 j) hgap

open scoped Matrix.Norms.L2Operator in
theorem physicalMassWeight_continuous (β m : ℝ)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    Continuous (physicalMassWeight (n:=n) β m) := by
  have h := Complex.continuous_re.comp (actual_weightedVacuum_continuous (n:=n) β m hgap)
  have he : physicalMassWeight (n:=n) β m =
      Complex.re ∘ (fun U : Config n => (gaugeDensity β U:ℂ) * vacuum U m) := by
    funext U
    change gaugeDensity β U * (vacuum U m).re =
      ((gaugeDensity β U:ℂ) * vacuum U m).re
    exact (Complex.re_ofReal_mul _ _).symm
  rw [he]
  exact h

open scoped Matrix.Norms.L2Operator in
theorem physicalMassWeight_integrable (β m : ℝ)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    Integrable (physicalMassWeight (n:=n) β m) (linkMeasure n) := by
  letI := actual_links_probability (n:=n)
  exact (physicalMassWeight_continuous β m hgap).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

open scoped Matrix.Norms.L2Operator in
theorem physicalMassZ_integral (β m : ℝ)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    physicalMassZ (n:=n) β m =
      ∫ U, physicalMassWeight β m U ∂linkMeasure n := by
  letI := actual_links_probability (n:=n)
  have hi := (actual_weightedVacuum_continuous (n:=n) β m hgap).integrable_of_hasCompactSupport
    (μ := linkMeasure n) (HasCompactSupport.of_compactSpace _)
  unfold physicalMassZ denominator physicalMassWeight
  change RCLike.re (∫ U : Config n, (gaugeDensity β U:ℂ) * vacuum U m ∂linkMeasure n) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    exact Complex.re_ofReal_mul _ _

def physicalHistorySea {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ) : Measure Ω :=
  ν.withDensity fun ω => ENNReal.ofReal
    (physicalMassWeight β m (links ω) / physicalMassZ (n:=n) β m)

/-- Literal normalization on the original Haar marginal. The denominator
identity is the old native PartitionIndex.massZ_eq on the same U01 source.
No arbitrary new probability measure is inserted. -/
theorem physical_history_probability {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (hl : Measurable links)
    (hmap : Measure.map links ν = linkMeasure n)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hi : Integrable (physicalMassWeight β m) (linkMeasure n))
    (hz : physicalMassZ (n:=n) β m =
      ∫ U, physicalMassWeight β m U ∂linkMeasure n)
    (hn : ∀ U : Config n, 0 ≤ physicalMassWeight β m U) :
    IsProbabilityMeasure (physicalHistorySea ν links β m) := by
  have hi' : Integrable (physicalMassWeight (n:=n) β m) (Measure.map links ν) := by
    rw [hmap]
    exact hi
  have he : (∫ ω, physicalMassWeight β m (links ω) ∂ν) =
      physicalMassZ (n:=n) β m := by
    rw [← integral_map hl.aemeasurable hi'.aestronglyMeasurable,hmap,← hz]
  have hquot : Integrable (fun ω => physicalMassWeight β m (links ω) /
      physicalMassZ (n:=n) β m) ν :=
    (hi'.comp_measurable hl).div_const _
  have h1 : (∫ ω, physicalMassWeight β m (links ω) /
      physicalMassZ (n:=n) β m ∂ν) = 1 := by
    rw [integral_div,he,div_self hZ.ne']
  constructor
  rw [physicalHistorySea,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hquot
      (Filter.Eventually.of_forall fun ω => div_nonneg (hn (links ω)) hZ.le),
    h1,ENNReal.ofReal_one]

theorem physical_sea_ae_admitted {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω))) :
    ∀ᵐ ω ∂physicalHistorySea ν links β m, gaugeDensity β (links ω) ≠ 0 := by
  have h := (hMeas.div_const (physicalMassZ (n:=n) β m)).ennreal_ofReal
  rw [physicalHistorySea,ae_withDensity_iff h]
  refine Filter.Eventually.of_forall fun ω hd hz => ?_
  apply hd
  simp [physicalMassWeight,hz]

/- Finite matrix Borel space is the literal Borel space of the original
matrix topology (the L2Operator norm has this finite product topology).
No changes to Config, the physical measure or its measurable space. -/
section MatrixBorel
open scoped Matrix.Norms.L2Operator
local instance actualOpMeasurableSpace : MeasurableSpace (Op n) := borel _
local instance actualOpBorelSpace : BorelSpace (Op n) := ⟨rfl⟩
local instance actualOpSecondCountable : SecondCountableTopology (Op n) :=
  inferInstanceAs (SecondCountableTopology (Slot n → Slot n → ℂ))

/- The original adjugate formula gives Borel inverse even on a
matrix whose positive-mass invertibility has not yet been tested. -/
omit [NeZero n] in
theorem actual_measurable_inverse {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Op n) (hA : Measurable A) :
    Measurable (fun ω => (A ω)⁻¹) := by
  have hc : Continuous (fun x : Op n => x) := continuous_id
  have hd : Measurable (fun ω => (A ω).det) := hc.matrix_det.measurable.comp hA
  have ha : Measurable (fun ω => (A ω).adjugate) := hc.matrix_adjugate.measurable.comp hA
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact hd.inv.smul ha

def actualCenteredExtension (U : Config n) (m : ℝ) : Op n :=
  (1-actualOverlapExtension U) *
    ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • actualOverlapExtension U)⁻¹

open scoped Matrix.Norms.L2Operator in
theorem actualCenteredExtension_eq (U : Config n) (m : ℝ)
    (hg : ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    actualCenteredExtension U m = centeredActual U m := by
  unfold actualCenteredExtension centeredActual massive
  rw [actualOverlapExtension_eq U hg]

open scoped Matrix.Norms.L2Operator in
theorem actualCenteredExtension_measurable (m : ℝ) :
    Measurable (fun U : Config n => actualCenteredExtension U m) := by
  have h := (actualOverlapExtension_continuous (n:=n)).measurable
  have hm : Measurable (fun U : Config n =>
      (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • actualOverlapExtension U) :=
    measurable_const.add (h.const_smul ((1-m:ℝ):ℂ))
  exact (measurable_const.sub h).mul (actual_measurable_inverse _ hm)

open scoped Matrix.Norms.L2Operator in
theorem actual_faceMarked_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m z τ : ℝ)
    (D0 : Site n → Finset (PositiveFace n)) (i : Slot n)
    (hl : Measurable links)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hgap : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
       ‖slack (wilsonH (links ω))‖ ≤ 1023/1024) :
    AEStronglyMeasurable (fun ω =>
      faceRosterMarked (links ω) m z τ D0 i) (physicalHistorySea ν links β m) := by
  have hz : Measurable (fun ω => faceAmplitude (links ω) z τ (D0 i.1)) :=
    (faceAmplitude_measurable z τ (D0 i.1)).comp hl
  have hk := (actualCenteredExtension_measurable (n:=n) m).comp hl
  have hvc : Continuous (fun A : Op n => (Pi.single i 1 : Slot n → ℂ) ᵥ* A) :=
    continuous_const.matrix_vecMul continuous_id
  have hv := hvc.measurable.comp hk
  have hsz : Measurable (fun ω =>
      literalRowSize (Pi.single i 1 ᵥ* actualCenteredExtension (links ω) m)^2) := by
    unfold literalRowSize
    exact (Measurable.sqrt (Finset.measurable_sum _ (fun j _ =>
      (((measurable_pi_apply j).comp hv).norm).pow_const 2))).pow_const 2
  have hmark := (hz.mul hsz).aestronglyMeasurable
    (μ := physicalHistorySea ν links β m)
  apply hmark.congr
  filter_upwards [physical_sea_ae_admitted ν links β m hMeas] with ω ha
  unfold faceRosterMarked literalMarked
  change faceAmplitude (links ω) z τ (D0 i.1) *
    literalRowSize (Pi.single i 1 ᵥ* actualCenteredExtension (links ω) m)^2 =
    faceAmplitude (links ω) z τ (D0 i.1) *
    literalRowSize (Pi.single i 1 ᵥ* centeredActual (links ω) m)^2
  rw [actualCenteredExtension_eq (links ω) m (hgap ω ha)]
end MatrixBorel

/-- Finite inverse-row cap directly from the original accretive half-overlap
identity: m ||e_i K_m||² = Re K_ii ≤ ||e_i K_m||. No spectral gap. -/
theorem actual_centered_row_cap (U : Config n) (m : ℝ)
    (hm : 0 < m) (hu : IsUnit (massive U m))
    (hn : star (overlap U) * overlap U = overlap U * star (overlap U))
    (hc : star (overlap U) * overlap U =
       (1/2:ℂ) • (overlap U + star (overlap U))) (i : Slot n) :
    literalRowSize (Pi.single i 1 ᵥ* centeredActual U m) ≤ 1/m := by
  let v : Slot n → ℂ := Pi.single i 1 ᵥ* centeredActual U m
  have hn0 : 0 ≤ literalRowSize v := Real.sqrt_nonneg _
  have hsize : ‖v i‖ ≤ literalRowSize v := by
    apply le_of_sq_le_sq _ hn0
    unfold literalRowSize
    rw [Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (mem_univ i)
  have hs : star (Pi.single i (1:ℂ) : Slot n → ℂ) = Pi.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [h]
  have hv := centered_reading U m hu hn hc (Pi.single i 1)
  change (v ⬝ᵥ star (Pi.single i 1)).re = _ at hv
  rw [hs,dotProduct_single,mul_one] at hv
  change (v i).re = m * literalRowSize v^2 at hv
  have hr : m * literalRowSize v^2 ≤ literalRowSize v :=
    hv ▸ (Complex.re_le_norm (v i)).trans hsize
  change literalRowSize v ≤ 1/m
  rw [le_div_iff₀ hm]
  by_cases hzero : literalRowSize v = 0
  · simp [hzero]
  · have hp : 0 < literalRowSize v := lt_of_le_of_ne hn0 (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hr]

/-- Finite integrability on the literal physical sea follows from an actual
Borel finite row, the bounded deterministic face amplitude, and the original
admitted positive-mass finite inverse norm bound. This is not a uniform in
mass estimate; the subsequent marked source estimate supplies that. -/
theorem physical_literalMarked_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (Z : Ω → Site n → ℝ) (i : Slot n)
    (hprob : IsProbabilityMeasure (physicalHistorySea ν links β m))
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hMarkMeas : AEStronglyMeasurable
      (fun ω => literalMarked (links ω) m (Z ω) i)
      (physicalHistorySea ν links β m))
    {Cz Ck : ℝ} (hCz : 0 ≤ Cz) (hZn : ∀ ω, 0 ≤ Z ω i.1)
    (hZb : ∀ ω, Z ω i.1 ≤ Cz)
    (hK : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      literalRowSize (Pi.single i 1 ᵥ* centeredActual (links ω) m)^2 ≤ Ck) :
    Integrable (fun ω => literalMarked (links ω) m (Z ω) i)
      (physicalHistorySea ν links β m) := by
  letI := hprob
  apply Integrable.of_bound hMarkMeas (Cz*Ck)
  filter_upwards [physical_sea_ae_admitted ν links β m hMeas] with ω ha
  change ‖Z ω i.1 * literalRowSize (Pi.single i 1 ᵥ* centeredActual (links ω) m)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hZn ω) (sq_nonneg _))]
  exact mul_le_mul (hZb ω) (hK ω ha) (sq_nonneg _) hCz

/- Integrability of the actual deterministic strong-face mark. Every
parameter is on the original physical positive sea and the finite original
admitted U01 overlap hypotheses; no moment estimate is assumed here. -/
open scoped Matrix.Norms.L2Operator in
theorem physical_faceMarked_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m z τ : ℝ)
    (D0 : Site n → Finset (PositiveFace n)) (i : Slot n)
    (hprob : IsProbabilityMeasure (physicalHistorySea ν links β m))
    (hl : Measurable links) (hm : 0 < m) (hz : 0 ≤ z)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hgap : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
       ‖slack (wilsonH (links ω))‖ ≤ 1023/1024)
    (hU : ∀ ω, gaugeDensity β (links ω) ≠ 0 → IsUnit (massive (links ω) m))
    (hN : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
        overlap (links ω) * star (overlap (links ω)))
    (hC : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
        (1/2:ℂ) • (overlap (links ω) + star (overlap (links ω)))) :
    Integrable (fun ω => faceRosterMarked (links ω) m z τ D0 i)
      (physicalHistorySea ν links β m) := by
  apply physical_literalMarked_integrable ν links β m
    (fun ω x => faceAmplitude (links ω) z τ (D0 x)) i hprob hMeas
    (actual_faceMarked_aestronglyMeasurable ν links β m z τ D0 i hl hMeas hgap)
    (Cz := Real.exp (2*z*(D0 i.1).card)) (Ck := (1/m)^2)
    (Real.exp_pos _).le
  · intro ω
    exact (faceAmplitude_pos _ _ _ _).le
  · intro ω
    exact faceAmplitude_bound _ _ _ _ hz
  · intro ω ha
    have h := actual_centered_row_cap (links ω) m hm (hU ω ha) (hN ω ha) (hC ω ha) i
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem physical_history_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hNonneg : ∀ ω, 0 ≤ physicalMassWeight β m (links ω))
    (F : Ω → ℝ) :
    (∫ ω, F ω ∂physicalHistorySea ν links β m) =
      ∫ ω, (physicalMassWeight β m (links ω) / physicalMassZ (n:=n) β m) * F ω ∂ν := by
  have h : Measurable fun ω =>
      physicalMassWeight β m (links ω) / physicalMassZ (n:=n) β m :=
    hMeas.div_const _
  rw [physicalHistorySea,integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) F]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  change (ENNReal.ofReal (physicalMassWeight β m (links ω) / physicalMassZ (n:=n) β m)).toReal • F ω =
    (physicalMassWeight β m (links ω) / physicalMassZ (n:=n) β m) * F ω
  rw [ENNReal.toReal_ofReal (div_nonneg (hNonneg ω) hZ.le),smul_eq_mul]

/-- Gauge-only tilted tests use precisely the original weighted Haar
marginal, independently of the normalized auxiliary history. This is
not an invariance of a history-dependent marked product under a new law. -/
theorem actual_physicalSea_marginal {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hl : Measurable links)
    (hmap : Measure.map links ν = linkMeasure n)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hNonneg : ∀ ω, 0 ≤ physicalMassWeight β m (links ω))
    (F : Config n → ℝ)
    (hF : AEStronglyMeasurable (fun U => physicalMassWeight β m U /
      physicalMassZ (n:=n) β m * F U) (linkMeasure n)) :
    (∫ ω, F (links ω) ∂physicalHistorySea ν links β m) =
      ∫ U, physicalMassWeight β m U / physicalMassZ (n:=n) β m * F U ∂linkMeasure n := by
  rw [physical_history_integral ν links β m hZ hMeas hNonneg]
  rw [← hmap] at hF
  rw [← integral_map hl.aemeasurable hF,hmap]

/-- The tilted mark is exactly the actual undivided source coefficient
with its original unit subtraction, integrated with the same positive sea.
The local assumptions are the original named finite U01/U02 overlap
normality/circle, positive mass invertibility, real vacuum, and raw
two-source k=0 identity. None is a multiscale estimate. -/
theorem physical_marked_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (Z : Ω → Site n → ℝ) (i : Slot n)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hNonneg : ∀ ω, 0 ≤ physicalMassWeight β m (links ω))
    (hU : ∀ ω, gaugeDensity β (links ω) ≠ 0 → IsUnit (massive (links ω) m))
    (hN : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
      overlap (links ω) * star (overlap (links ω)))
    (hC : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
      (1/2:ℂ) • (overlap (links ω) + star (overlap (links ω))))
    (hV : ∀ ω, gaugeDensity β (links ω) ≠ 0 → (vacuum (links ω) m).im = 0)
    (hRaw : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      fieldWord (links ω) m 2 (markedRawRows i) =
      ((Pi.single i 1 ᵥ* ((massive (links ω) m)⁻¹ * (-charge))) ⬝ᵥ
        (charge *ᵥ Pi.single i 1)) * vacuum (links ω) m) :
    m * (1-m) * (∫ ω, literalMarked (links ω) m (Z ω) i
        ∂physicalHistorySea ν links β m) =
      (∫ ω, gaugeDensity β (links ω) * Z ω i.1 *
        (fieldWord (links ω) m 2 (markedRawRows i) - vacuum (links ω) m).re ∂ν) /
        physicalMassZ (n:=n) β m := by
  rw [physical_history_integral ν links β m hZ hMeas hNonneg,
    ← integral_const_mul, ← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  by_cases ha : gaugeDensity β (links ω) = 0
  · simp [physicalMassWeight,ha]
  · have he := marked_undivided_reading (links ω) m (Z ω) (hU ω ha) (hN ω ha)
      (hC ω ha) i (hV ω ha)
      (marked_raw_source_matching (links ω) m i actual_charge_inverse (hRaw ω ha))
    unfold physicalMassWeight
    calc
      _ = gaugeDensity β (links ω) *
        (m * (1-m) * (vacuum (links ω) m).re * literalMarked (links ω) m (Z ω) i) /
        physicalMassZ (n:=n) β m := by ring
      _ = _ := by rw [he]; ring

/-- Integrate exactly the two partner equalities on the actual physical
sea; the numerical inverse outside the collar is irrelevant because the
original gaugeDensity there is zero. -/
theorem physical_partner_integrals {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (Z : Ω → Site n → ℝ) (o : Site n) (c : Fin 3)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hMeas : Measurable (fun ω => physicalMassWeight β m (links ω)))
    (hNonneg : ∀ ω, 0 ≤ physicalMassWeight β m (links ω))
    (hpair : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
       literalMarked (links ω) m (Z ω) (o,(0:Fin 4),c) =
         literalMarked (links ω) m (Z ω) (o,(1:Fin 4),c) ∧
       literalMarked (links ω) m (Z ω) (o,(2:Fin 4),c) =
         literalMarked (links ω) m (Z ω) (o,(3:Fin 4),c)) :
    (∫ ω, literalMarked (links ω) m (Z ω) (o,(0:Fin 4),c)
      ∂physicalHistorySea ν links β m) =
      (∫ ω, literalMarked (links ω) m (Z ω) (o,(1:Fin 4),c)
      ∂physicalHistorySea ν links β m) ∧
    (∫ ω, literalMarked (links ω) m (Z ω) (o,(2:Fin 4),c)
      ∂physicalHistorySea ν links β m) =
      (∫ ω, literalMarked (links ω) m (Z ω) (o,(3:Fin 4),c)
      ∂physicalHistorySea ν links β m) := by
  constructor <;>
    simp_rw [physical_history_integral ν links β m hZ hMeas hNonneg]
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases ha : gaugeDensity β (links ω) = 0
    · simp [physicalMassWeight,ha]
    · dsimp only
      rw [(hpair ω ha).1]
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases ha : gaugeDensity β (links ω) = 0
    · simp [physicalMassWeight,ha]
    · dsimp only
      rw [(hpair ω ha).2]

/-- The original first member of each signed chiral pair. -/
def firstSpin (minus : Bool) : Fin 4 := if minus then 2 else 0

/-- This is the original color singlet raw pair, including its unit contact
subtraction, before the division by 1-m into the unscaled X convention. -/
def markedColorSource (U : Config n) (m : ℝ) (Z : Site n → ℝ)
    (o : Site n) (minus : Bool) (c : Fin 3) : ℝ :=
  Z o * (fieldWord U m 2 (markedRawRows (o,firstSpin minus,c)) -
    vacuum U m).re

/- The actual original weighted raw coefficient with its unit subtraction,
times the literal Borel bounded strong-face amplitude, is integrable under
the original Haar measure and hence under any normalized history pushforward. -/
open scoped Matrix.Norms.L2Operator in
theorem actual_weightedColorSource_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m z τ : ℝ)
    (D0 : Site n → Finset (PositiveFace n)) (o : Site n) (minus : Bool) (c : Fin 3)
    (hz : 0 ≤ z) (hl : Measurable links) (hmap : Measure.map links ν = linkMeasure n)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    Integrable (fun ω =>
      gaugeDensity β (links ω) * markedColorSource (links ω) m
        (fun x => faceAmplitude (links ω) z τ (D0 x)) o minus c) ν := by
  letI := actual_links_probability (n:=n)
  let F := fun U : Config n =>
    gaugeDensity β U *
      (fieldWord U m 2 (markedRawRows (o,firstSpin minus,c)) - vacuum U m).re
  have hcF : Continuous F := by
    have h := Complex.continuous_re.comp
      ((actual_weighted_constantWord_continuous β m 2
        (markedRawRows (o,firstSpin minus,c)) hgap).sub
        (actual_weightedVacuum_continuous (n:=n) β m hgap))
    have he : F = Complex.re ∘
        ((fun U : Config n => (gaugeDensity β U:ℂ) *
          fieldWord U m 2 (markedRawRows (o,firstSpin minus,c))) -
         (fun U : Config n => (gaugeDensity β U:ℂ) * vacuum U m)) := by
      funext U
      change gaugeDensity β U *
        (fieldWord U m 2 (markedRawRows (o,firstSpin minus,c)) - vacuum U m).re =
        ((gaugeDensity β U:ℂ) * fieldWord U m 2 (markedRawRows (o,firstSpin minus,c)) -
          (gaugeDensity β U:ℂ) * vacuum U m).re
      rw [Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_sub]
    rw [he]
    exact h
  have hiF : Integrable F (linkMeasure n) :=
    hcF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAmp := (faceAmplitude_measurable z τ (D0 o)).aestronglyMeasurable
    (μ := linkMeasure n)
  have hAmpB : ∀ᵐ U ∂linkMeasure n,
      ‖faceAmplitude U z τ (D0 o)‖ ≤ Real.exp (2*z*(D0 o).card) := by
    refine Filter.Eventually.of_forall fun U => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (faceAmplitude_pos _ _ _ _).le]
    exact faceAmplitude_bound U z τ (D0 o) hz
  have hi : Integrable (fun U => F U * faceAmplitude U z τ (D0 o)) (linkMeasure n) :=
    hiF.mul_bdd hAmp hAmpB
  rw [← hmap] at hi
  convert hi.comp_measurable hl using 1
  funext ω
  simp only [Function.comp_apply]
  unfold markedColorSource F
  ring

/-- Once the actual analytic rooted signed color-singlet estimate is supplied
as an estimate of the literal contact-subtracted coefficient, this finite
theorem gives the individual MovingActual row moment. The coefficient
identity used in hExact is exactly physical_marked_integral above, not an
unrelated fitted row, and hX is the actual undivided color-source bound. -/
theorem color_source_controls_row {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m : ℝ)
    (Z : Ω → Site n → ℝ) (o : Site n) (minus : Bool) (c₀ : Fin 3)
    (P : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hNonneg : ∀ ω, 0 ≤ Z ω o)
    (hI : ∀ c, Integrable
      (fun ω => gaugeDensity β (links ω) * markedColorSource (links ω) m (Z ω) o minus c) ν)
    (hExact : ∀ c,
      m*(1-m)*(∫ ω, literalMarked (links ω) m (Z ω) (o,firstSpin minus,c)
        ∂physicalHistorySea ν links β m) =
      (∫ ω, gaugeDensity β (links ω) * markedColorSource (links ω) m (Z ω) o minus c ∂ν) /
        physicalMassZ (n:=n) β m)
    (hX : (∫ ω, gaugeDensity β (links ω) *
      (∑ c : Fin 3, markedColorSource (links ω) m (Z ω) o minus c) ∂ν) /
      physicalMassZ (n:=n) β m ≤ m*(1-m)*P) :
    (∫ ω, literalMarked (links ω) m (Z ω) (o,firstSpin minus,c₀)
      ∂physicalHistorySea ν links β m) ≤ P := by
  let A : Fin 3 → ℝ := fun c =>
    ∫ ω, literalMarked (links ω) m (Z ω) (o,firstSpin minus,c)
      ∂physicalHistorySea ν links β m
  have hA (c : Fin 3) : 0 ≤ A c := by
    apply integral_nonneg
    intro ω
    exact mul_nonneg (hNonneg ω) (sq_nonneg _)
  have hsub : A c₀ ≤ ∑ c : Fin 3, A c :=
    Finset.single_le_sum (fun c _ => hA c) (mem_univ c₀)
  have hs : m*(1-m)*(∑ c : Fin 3, A c) ≤ m*(1-m)*P := by
    rw [Finset.mul_sum]
    simp_rw [A,hExact]
    rw [← Finset.sum_div,← integral_finsetSum _ (fun c _ => hI c)]
    simp_rw [← Finset.mul_sum]
    exact hX
  have hpos : 0 < m*(1-m) := mul_pos hm (sub_pos.mpr hm1)
  exact hsub.trans (le_of_mul_le_mul_left hs hpos)

/-- Literal MovingActual full-mark proxy, with mu=h² in its actual_selection
call, on the original physical positive sea. All spin/color/site rows,
not only the hot subset, are summed. -/
def actualTotalMark {Ω : Type*} (links : Ω → Config n) (m h r : ℝ)
    (Z : Ω → Site n → ℝ) (ω : Ω) : ℝ :=
  4 * h^2 * r * ∑ i, literalMarked (links ω) m (Z ω) i

theorem actual_totalMark_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m h r M : ℝ)
    (Z : Ω → Site n → ℝ) (hr : 0 ≤ r) (hM : 0 < M)
    (hn : ∀ ω t, 0 ≤ Z ω t) {P : ℝ}
    (hi : ∀ i, Integrable (fun ω => literalMarked (links ω) m (Z ω) i)
      (physicalHistorySea ν links β m))
    (hp : ∀ i, (∫ ω, literalMarked (links ω) m (Z ω) i
      ∂physicalHistorySea ν links β m) ≤ P) :
    (physicalHistorySea ν links β m).real
      {ω | M ≤ actualTotalMark links m h r Z ω} ≤
        48 * (n:ℝ)^4 * h^2 * r * P / M := by
  let law := physicalHistorySea ν links β m
  have ht : Integrable (actualTotalMark links m h r Z) law :=
    (integrable_finsetSum univ fun i _ => hi i).const_mul (4*h^2*r)
  have h0 : 0 ≤ᵐ[law] actualTotalMark links m h r Z := by
    apply Filter.Eventually.of_forall
    intro ω
    exact mul_nonneg (by positivity : 0 ≤ 4*h^2*r)
      (sum_nonneg fun i _ => mul_nonneg (hn ω i.1) (sq_nonneg _))
  change law.real {ω | M ≤ actualTotalMark links m h r Z ω} ≤ _
  rw [le_div_iff₀' hM]
  refine (mul_meas_ge_le_integral_of_nonneg h0 ht M).trans ?_
  unfold actualTotalMark
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ P (fun i _ => hp i))
    (by positivity : 0 ≤ 4*h^2*r)).trans_eq ?_
  have hcard : Fintype.card (Slot n) = 12*n^4 := by
    simp only [Slot,Site,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [nsmul_eq_mul,card_univ,hcard]
  push_cast
  ring

/- Exact receiving bridge: on the one physical sea the original
analytic color singlet bound, in its explicit undivided fieldWord
and unit-contact convention, pays the full MovingActual event.
The hX hypothesis is the actual fixed-root source proved in the
analytic polynomial tilt ledger, not an abstract per-row moment. -/
open scoped Matrix.Norms.L2Operator in
theorem actualObserverMarkov_from_colorSource {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (links : Ω → Config n) (β m z τ h r M P : ℝ)
    (D0 : Site n → Finset (PositiveFace n))
    (hl : Measurable links) (hmap : Measure.map links ν = linkMeasure n) (hm : 0 < m) (hm1 : m < 1) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hM : 0 < M)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hNonneg0 : ∀ U : Config n, 0 ≤ physicalMassWeight β m U)
    (hgap0 : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024)
    (hU : ∀ ω, gaugeDensity β (links ω) ≠ 0 → IsUnit (massive (links ω) m))
    (hN : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
      overlap (links ω) * star (overlap (links ω)))
    (hC : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      star (overlap (links ω)) * overlap (links ω) =
      (1/2:ℂ) • (overlap (links ω) + star (overlap (links ω))))
    (hV : ∀ ω, gaugeDensity β (links ω) ≠ 0 → (vacuum (links ω) m).im = 0)
    (hMajor : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      (majoranaMatrix (links ω) m)ᵀ = -majoranaMatrix (links ω) m)
    (hRaw : ∀ i ω, gaugeDensity β (links ω) ≠ 0 →
      fieldWord (links ω) m 2 (markedRawRows i) =
      ((Pi.single i 1 ᵥ* ((massive (links ω) m)⁻¹ * (-charge))) ⬝ᵥ
        (charge *ᵥ Pi.single i 1)) * vacuum (links ω) m)
    (hX : ∀ o minus,
      (∫ ω, gaugeDensity β (links ω) *
        (∑ c : Fin 3, markedColorSource (links ω) m
          (fun x => faceAmplitude (links ω) z τ (D0 x)) o minus c) ∂ν) /
        physicalMassZ (n:=n) β m ≤ m*(1-m)*P) :
    (physicalHistorySea ν links β m).real {ω | M ≤
      actualTotalMark links m h r (fun ω x => faceAmplitude (links ω) z τ (D0 x)) ω} ≤
        48 * (n:ℝ)^4 * h^2 * r * P / M := by
  let Z : Ω → Site n → ℝ := fun ω x => faceAmplitude (links ω) z τ (D0 x)
  let law := physicalHistorySea ν links β m
  have hprob := physical_history_probability ν links β m hl hmap hZ
    (physicalMassWeight_integrable β m hgap0) (physicalMassZ_integral β m hgap0) hNonneg0
  have hMeas := (physicalMassWeight_continuous β m hgap0).measurable.comp hl
  have hNonneg : ∀ ω, 0 ≤ physicalMassWeight β m (links ω) := fun ω => hNonneg0 (links ω)
  have hgap : ∀ ω, gaugeDensity β (links ω) ≠ 0 →
      ‖slack (wilsonH (links ω))‖ ≤ 1023/1024 := fun ω => hgap0 (links ω)
  have hJ (o : Site n) (minus : Bool) (c : Fin 3) :=
    actual_weightedColorSource_integrable ν links β m z τ D0 o minus c hz hl hmap hgap0
  have hz0 (ω : Ω) (x : Site n) : 0 ≤ Z ω x :=
    (faceAmplitude_pos _ _ _ _).le
  have hi (i : Slot n) : Integrable
      (fun ω => literalMarked (links ω) m (Z ω) i) law :=
    physical_faceMarked_integrable ν links β m z τ D0 i hprob hl hm hz
      hMeas hgap hU hN hC
  have hfirst (o : Site n) (minus : Bool) (c : Fin 3) :
      (∫ ω, literalMarked (links ω) m (Z ω) (o,firstSpin minus,c) ∂law) ≤ P := by
    apply color_source_controls_row ν links β m Z o minus c P hm hm1
      (fun ω => hz0 ω o) (hJ o minus) _ (hX o minus)
    intro c'
    simpa only [markedColorSource,mul_assoc] using
      physical_marked_integral ν links β m Z (o,firstSpin minus,c')
        hZ hMeas hNonneg hU hN hC hV (hRaw _)
  have hp (o : Site n) (c : Fin 3) :=
    physical_partner_integrals ν links β m Z o c hZ hMeas hNonneg
      (fun ω ha => marked_partner_equal (links ω) m (Z ω) (hU ω ha) hm hm1
        (hN ω ha) (hC ω ha) (hMajor ω ha) o c)
  have hall (i : Slot n) :
      (∫ ω, literalMarked (links ω) m (Z ω) i ∂law) ≤ P := by
    rcases i with ⟨o,t,c⟩
    have ht : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases ht t with rfl | rfl | rfl | rfl
    · simpa [firstSpin] using hfirst o false c
    · rw [← (hp o c).1]
      simpa [firstSpin] using hfirst o false c
    · simpa [firstSpin] using hfirst o true c
    · rw [← (hp o c).2]
      simpa [firstSpin] using hfirst o true c
  exact actual_totalMark_bound ν links β m h r M Z hr hM hz0 hi hall

/-- A chronological deterministic record map of the actual microscopic Haar
field and the full original auxiliary probability. The source proof of the
original eligible-tag/noise/repair kernels is ACTUAL-CHRONOLOGICAL-HISTORY-SEA.
This finite receiver uses the actual Config and linkMeasure, not a fitted
history or new sea. -/
def actualChronologicalRawLaw {Aux Ω : Type*} [MeasurableSpace Aux]
    [MeasurableSpace Ω] (η : Measure Aux)
    (H : Config n × Aux → Ω) : Measure Ω :=
  Measure.map H ((linkMeasure n).prod η)

omit [NeZero n] in
theorem actual_chronological_link_marginal {Aux Ω : Type*}
    [MeasurableSpace Aux] [MeasurableSpace Ω]
    (η : Measure Aux) [IsProbabilityMeasure η]
    (H : Config n × Aux → Ω) (links : Ω → Config n)
    (hH : Measurable H) (hl : Measurable links)
    (hbase : ∀ a, links (H a) = a.1) :
    Measure.map links (actualChronologicalRawLaw η H) = linkMeasure n := by
  letI := actual_links_probability (n:=n)
  unfold actualChronologicalRawLaw
  rw [Measure.map_map hl hH]
  have he : links ∘ H = Prod.fst := by
    funext a
    exact hbase a
  rw [he,Measure.map_fst_prod,measure_univ,one_smul]

open scoped Matrix.Norms.L2Operator in
theorem actual_chronological_sea_probability {Aux Ω : Type*}
    [MeasurableSpace Aux] [MeasurableSpace Ω]
    (η : Measure Aux) [IsProbabilityMeasure η]
    (H : Config n × Aux → Ω) (links : Ω → Config n)
    (hH : Measurable H) (hl : Measurable links)
    (hbase : ∀ a, links (H a) = a.1) (β m : ℝ)
    (hZ : 0 < physicalMassZ (n:=n) β m)
    (hn : ∀ U : Config n, 0 ≤ physicalMassWeight β m U)
    (hgap : ∀ U : Config n, gaugeDensity β U ≠ 0 →
      ‖slack (wilsonH U)‖ ≤ 1023/1024) :
    IsProbabilityMeasure (physicalHistorySea (actualChronologicalRawLaw η H)
      links β m) :=
  physical_history_probability _ links β m hl
    (actual_chronological_link_marginal η H links hH hl hbase)
    hZ (physicalMassWeight_integrable β m hgap)
    (physicalMassZ_integral β m hgap) hn

#print axioms U07ActualTiltSource.actual_chronological_link_marginal
#print axioms U07ActualTiltSource.actual_chronological_sea_probability
#print axioms U07ActualTiltSource.physicalMassWeight_integrable
#print axioms U07ActualTiltSource.physicalMassZ_integral
#print axioms U07ActualTiltSource.physical_history_probability
#print axioms U07ActualTiltSource.physical_sea_ae_admitted
#print axioms U07ActualTiltSource.actual_faceMarked_aestronglyMeasurable
#print axioms U07ActualTiltSource.actual_centered_row_cap
#print axioms U07ActualTiltSource.physical_literalMarked_integrable
#print axioms U07ActualTiltSource.physical_faceMarked_integrable
#print axioms U07ActualTiltSource.physical_history_integral
#print axioms U07ActualTiltSource.actual_physicalSea_marginal
#print axioms U07ActualTiltSource.physical_marked_integral
#print axioms U07ActualTiltSource.physical_partner_integrals
#print axioms U07ActualTiltSource.actual_weightedColorSource_integrable
#print axioms U07ActualTiltSource.color_source_controls_row
#print axioms U07ActualTiltSource.actual_totalMark_bound
#print axioms U07ActualTiltSource.actualObserverMarkov_from_colorSource

end U07ActualTiltSource
