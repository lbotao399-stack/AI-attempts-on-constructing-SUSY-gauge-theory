import ChargeLimit.ChooseFit
import ChargeLimit.Defect
import ChargeLimit.LatticeRead

/-! One bounded, nonnegative scalar statistic on sector data. Its
vanishing in the mean is equivalent to the target sector condition
with the physical word domains. This is distinct from fitting the
unseparated mean itself. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily)

theorem continuous_readings (s : B.MomentBatch) (x : Fit) :
    Continuous (fun a => readings B a s x) := by
  have hp : Continuous (fun a : Measurements B => (a,x)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun p : Measurements B × Fit => readings B p.1 s p.2) :=
    (continuous_pi fun q : ↥s.val => continuous_row B q.val).prodMk (continuous_energy B)
  exact hc.comp hp

theorem measurable_defect : Measurable (defect B) := by
  unfold defect best
  refine Measurable.iSup fun s => Measurable.iInf fun q => ?_
  exact measurable_const.min (continuous_readings B s (rationalFit q)).norm.measurable

def statistic (R : QuantumTheory) := defect B (measurements B (sector R))

theorem statistic_zero {R : QuantumTheory} (W : IsWightman R) (hi : Interacting R) :
    statistic B R = 0 ↔ ∃ z y w, WardData (kin W) z y w := by
  rw [statistic,defect_zero,sector_iff B W hi]

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  [IsFiniteMeasure P]

theorem integrable_statistic (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hm : OrderedMeasurable P T) :
    Integrable (fun s => statistic B (T s)) P := by
  have he := (measurable_defect B).comp_aemeasurable (bank_measurable hw hm B)
  apply (integrable_const (μ:=P) (1:ℝ)).mono' he.aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (defect_bounds B _).1]
    exact (defect_bounds B _).2

theorem statistic_mean (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s))
    (hm : OrderedMeasurable P T) :
    (∫ s, statistic B (T s) ∂P) = 0 ↔ SectorTests B P T := by
  have hi := integrable_statistic B (hw.mono fun _ => And.left) hm
  have hn : 0 ≤ᵐ[P] fun s => statistic B (T s) :=
    Eventually.of_forall fun _ => (defect_bounds B _).1
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro he
    filter_upwards [he,hw] with s hs h
    exact ⟨h.1,h.2,(defect_zero B _).mp hs⟩
  · intro he
    exact he.mono fun _ h => (defect_zero B _).mpr h.2.2

end ChargeLimit.Ordered
