import LocalTrace

/-!
# One reference law for both records on each scheduled history
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

def coupled {H : Paths n m} (P Q : record H) : Prop :=
  ∃ _ : MeasurableSpace H.past, Nonempty (historyLaw H) ∧ seen P ∧ seen Q

theorem coupled.start (e : m = n) : coupled (record.start e) (record.start e) := by
  subst m
  letI : MeasurableSpace (Paths.start (n:=n) rfl).past := inferInstanceAs (MeasurableSpace Unit)
  have s : seen (record.start (n:=n) rfl) := fun _ _ => measurable_const
  refine ⟨this,⟨⟨Measure.dirac (),inferInstance,fun _ => 1,measurable_const,
    measurable_fst,?_⟩⟩,s,s⟩
  intro V f _
  change f () = ∫⁻ z : Unit, 1 * f z ∂Measure.dirac ()
  rw [lintegral_dirac,one_mul]

variable {H : Paths n m} {P Q : record H}

theorem coupled.step (a : coupled P Q) (d : Draw m k) (D : Layer m k)
    (R T : Config m → d.P.label → Config k → Matrix (Slot k) (Slot m) ℂ)
    (p : measuredStep (d:=d) R) (q : measuredStep (d:=d) T) :
    coupled (record.next P d D R) (record.next Q d D T) := by
  obtain ⟨inst,⟨b⟩,s,t⟩ := a
  letI : MeasurableSpace d.P.label := ⊤
  haveI : MeasurableSingletonClass d.P.label := ⟨fun _ => trivial⟩
  exact ⟨joinSpace H d D,⟨b.join d D⟩,s.step D p,t.step D q⟩

theorem coupled.move (a : coupled P Q) (e : m = k) :
    coupled (record.move P e) (record.move Q e) := by
  subst k
  exact a

variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}

def measuredFactors (R : factors z) := ∀ i hi, measuredStep (d:=z.draw i hi) (R i hi)

theorem Schedule.measured_initial (z : Schedule t σ) (h : TaylorHistory t σ) :
    measuredFactors (z.initial h) :=
  fun _ _ => measuredStep.initial _ _

theorem Schedule.coupled_at (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (R T : factors z) (p : measuredFactors R) (q : measuredFactors T)
    (l : ℕ) (hl : l ≤ t.depth) :
    coupled (z.prodAt h first R l hl) (z.prodAt h first T l hl) := by
  induction l with
  | zero => rw [prodAt,prodAt]; exact coupled.start first
  | succ i ih =>
    rw [prodAt,prodAt]
    exact (ih _).step _ _ _ _ (p i hl) (q i hl)

theorem Schedule.coupled_rows (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (R : factors z) (p : measuredFactors R) :
    coupled (z.product h first side (z.initial h)) (z.product h first side R) :=
  (z.coupled_at h first _ _ (z.measured_initial h) p _ le_rfl).move side

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.coupled.start
#print axioms XuGap.MagneticGrid.Centered.coupled.step
#print axioms XuGap.MagneticGrid.Centered.coupled.move
#print axioms XuGap.MagneticGrid.Centered.Schedule.measured_initial
#print axioms XuGap.MagneticGrid.Centered.Schedule.coupled_at
#print axioms XuGap.MagneticGrid.Centered.Schedule.coupled_rows

/-!
# Probability and the microscopic link marginal on all Borel events
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {H : Paths n m} [MeasurableSpace H.past]

def historyLaw.law (a : historyLaw H) :=
  ((linkMeasure m).prod a.ref).withDensity a.weight

theorem historyLaw.exact (a : historyLaw H) {f : Config m × H.past → ℝ≥0∞}
    (p : Measurable f) :
    ∫⁻ z, f z ∂a.law = H.integrate (fun V u => f (V,u)) := by
  haveI := a.finite
  rw [historyLaw.law,lintegral_withDensity_eq_lintegral_mul _ a.meas p]
  refine Eq.trans (lintegral_prod (a.weight * f) (a.meas.mul p).aemeasurable) ?_
  exact lintegral_congr fun V => (a.eval V (fun u => f (V,u))
    (p.comp (measurable_const.prodMk measurable_id))).symm

theorem historyLaw.one (a : historyLaw H) (unit : H.integrate (fun _ _ => 1) = 1) :
    IsProbabilityMeasure a.law := by
  constructor
  simpa using (a.exact (measurable_const (a:=(1:ℝ≥0∞)))).trans unit

def originalOn (H : Paths n m) : Prop :=
  ∀ f : Config n → ℝ, Measurable f → Integrable f (linkMeasure n) → (∀ U, 0 ≤ f U) →
    H.integrate (fun V u => ENNReal.ofReal (f (H.source V u))) =
      ENNReal.ofReal (∫ U, f U ∂linkMeasure n)

theorem historyLaw.marginal (a : historyLaw H) (o : originalOn H) :
    Measure.map (Function.uncurry H.source) a.law = linkMeasure n := by
  ext s hs
  let f : Config n → ℝ := s.indicator (fun _ => 1)
  have p : Measurable f := measurable_const.indicator hs
  have i : Integrable f (linkMeasure n) := (integrable_const (1:ℝ)).indicator hs
  have r : ∀ U, 0 ≤ f U := fun U => Set.indicator_nonneg (fun _ _ => zero_le_one) U
  have g := (a.exact (p.comp a.source).ennreal_ofReal).trans (o f p i r)
  rw [Measure.map_apply a.source hs]
  have q : (fun z => ENNReal.ofReal ((f ∘ Function.uncurry H.source) z)) =
      (Function.uncurry H.source ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext z
    by_cases h : Function.uncurry H.source z ∈ s <;> simp [f,h]
  rw [q,lintegral_indicator (a.source hs),lintegral_const,Measure.restrict_apply_univ] at g
  simpa [f,integral_indicator hs,measureReal_def] using g

variable {t : PrimaryHistory} {σ : HistoryScale}

theorem Schedule.original_measure (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m)
    [MeasurableSpace (z.paths h first side).past] (a : historyLaw (z.paths h first side)) :
    IsProbabilityMeasure a.law ∧
    Measure.map (Function.uncurry (z.paths h first side).source) a.law = linkMeasure n :=
  ⟨a.one (z.original_unit h first side),a.marginal (z.original_links h first side)⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.historyLaw.exact
#print axioms XuGap.MagneticGrid.Centered.historyLaw.one
#print axioms XuGap.MagneticGrid.Centered.historyLaw.marginal
#print axioms XuGap.MagneticGrid.Centered.Schedule.original_measure
