import LocalStencil

/-!
# The exact positive reading with two measured copies and a single unchanged probe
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

open Matrix MeasureTheory
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
attribute [local instance] Choices.finite

abbrev tests (k n : ℕ) := RootColor k → Fields n

def regress (A : Matrix (Slot m) (Slot n) ℂ) (u : tests k m) : tests k n :=
  fun j => actColumn Aᴴ (u j)

def probes (k : ℕ) : tests k k := fun j => fieldUnit j 0

def defects [NeZero n] (U : Config n) (u v w : tests k n) : ℝ :=
  ∑ i, ∑ j, response (plusKet n) (fineKet U) (u i - v i) (w j)

theorem defects_nn [NeZero n] (U : Config n) (u v w : tests k n) :
    0 ≤ defects U u v w := by
  obtain ⟨_,l,e⟩ := plus_choice n
  obtain ⟨_,r,p⟩ := fine_choice U
  unfold defects
  rw [e,p]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => response_nn l r _ _

theorem defects_self [NeZero n] (U : Config n) (u w : tests k n) :
    defects U u u w = 0 := by
  have e (y : Fields n) : response (plusKet n) (fineKet U) 0 y = 0 := by
    simpa using response_line (plusKet n) (fineKet U) y y 0 0
  simp [defects,e]

theorem regress_mul (A : Matrix (Slot m) (Slot n) ℂ) (B : Matrix (Slot n) (Slot k) ℂ)
    {l : ℕ} (u : tests l m) : regress (A*B) u = regress B (regress A u) := by
  funext i
  rw [regress,conjTranspose_mul,column_comp]
  rfl

theorem regress_one (u : tests k n) : regress (1:Op n) u = u := by
  funext i
  rw [regress,conjTranspose_one,column_self]

def leafCost (b : Micro S) (U : Config b.side) (u v w : tests k b.side) :=
  ENNReal.ofReal (40 * (Real.exp (-b.u) * twistedGauge b.β U) * defects U u v w)

def partialTrace (b : Micro S) (H : Paths b.side n) (P Q : record H) (V : Config n)
    (u v w : tests k n) :=
  H.take V fun a => leafCost b (H.source V a) (regress (P V a) u) (regress (Q V a) v)
    (regress (P V a) w)

theorem partial_start (b : Micro S) (U : Config b.side) (u v w : tests k b.side) :
    partialTrace b (Paths.start rfl) (record.start rfl) (record.start rfl) U u v w =
    leafCost b U u v w := by
  change leafCost b U (regress 1 u) (regress 1 v) (regress 1 w) = _
  rw [regress_one,regress_one,regress_one]

theorem partial_step {H : Paths b.side n} (P Q : record H) (d : Draw n m) (D : Layer n m)
    (R T : Config n → d.P.label → Config m → Matrix (Slot m) (Slot n) ℂ)
    (V : Config m) (u v w : tests k m) :
    partialTrace b (H.join d D) (record.next P d D R) (record.next Q d D T) V u v w =
      ∫⁻ U, ∑ a, ENNReal.ofReal (d.mass a U V) *
        partialTrace b H P Q U (regress (R U a V) u) (regress (T U a V) v)
          (regress (R U a V) w) ∂linkMeasure n := by
  simp only [partialTrace,Paths.join,record.next,regress_mul]

def totalTrace (b : Micro S) (H : Paths b.side S.n) (P Q : record H) :=
  ∫⁻ V, partialTrace b H P Q V (probes S.n) (probes S.n) (probes S.n) ∂linkMeasure S.n

theorem total_exact {H : Paths b.side S.n} (P Q : record H) (a : correct P) :
    totalTrace b H P Q = H.integrate (observedLoss b H (matrixRows Q)) := by
  have f (V : Config S.n) (j : H.past) : H.rows V j = regress (P V j) (probes S.n) :=
    funext fun i => a.rows V j i
  unfold totalTrace Paths.integrate
  apply lintegral_congr
  intro V
  unfold partialTrace
  apply congrArg (H.take V)
  funext j
  rw [observedLoss,f]
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.defects_nn
#print axioms XuGap.MagneticGrid.Centered.defects_self
#print axioms XuGap.MagneticGrid.Centered.regress_mul
#print axioms XuGap.MagneticGrid.Centered.regress_one
#print axioms XuGap.MagneticGrid.Centered.partial_start
#print axioms XuGap.MagneticGrid.Centered.partial_step
#print axioms XuGap.MagneticGrid.Centered.total_exact

/-!
# Tagged factors on the joint Borel spaces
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

def measuredStep {d : Draw m k}
    (R : Config m → d.P.label → Config k → Matrix (Slot k) (Slot m) ℂ) : Prop :=
  ∀ a i j, Measurable (fun p : Config m × Config k => R p.1 a p.2 i j)

theorem measuredStep.initial (d : Draw m k) (D : Layer m k) :
    measuredStep (d:=d) (fun U a V => D.S (d.input a (U,V))) :=
  fun a i j => (D.cont i j).measurable.comp (d.meas a)

variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [Countable γ] [MeasurableSingletonClass γ]

theorem measured_tag (f : α → γ → β → δ)
    (h : ∀ a, Measurable (fun z : α × β => f z.1 a z.2))
    {τ : Type} [MeasurableSpace τ] {U : τ → α} {V : τ → β} {a : τ → γ}
    (u : Measurable U) (v : Measurable V) (p : Measurable a) :
    Measurable (fun x => f (U x) (a x) (V x)) := by
  have b : Measurable (fun q : (α × β) × γ => f q.1.1 q.2 q.1.2) :=
    measurable_from_prod_countable h
  exact b.comp ((u.prodMk v).prodMk p)

variable {H : Paths n m} [MeasurableSpace H.past] {P Q : record H}

def seen (P : record H) :=
  ∀ i j, Measurable (fun z : Config m × H.past => P z.1 z.2 i j)

variable {d : Draw m k} [MeasurableSpace d.P.label] [MeasurableSingletonClass d.P.label]

abbrev joinSpace (H : Paths n m) [MeasurableSpace H.past] (d : Draw m k)
    [MeasurableSpace d.P.label] (D : Layer m k) : MeasurableSpace (H.join d D).past :=
  inferInstanceAs (MeasurableSpace (Config m × d.P.label × H.past))

theorem seen.step (p : seen P) (D : Layer m k)
    {R : Config m → d.P.label → Config k → Matrix (Slot k) (Slot m) ℂ}
    (q : measuredStep (d:=d) R) :
    letI := joinSpace H d D
    seen (record.next P d D R) := by
  letI := joinSpace H d D
  intro i j
  change Measurable fun z : Config k × Config m × d.P.label × H.past =>
    (R z.2.1 z.2.2.1 z.1 * P z.2.1 z.2.2.2) i j
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
  · exact measured_tag (fun U a V => R U a V i l) (fun a => q a i l)
      measurable_snd.fst measurable_fst measurable_snd.snd.fst
  · exact (p l j).comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)

theorem measured_mass (d : Draw m k) [MeasurableSpace d.P.label] [MeasurableSingletonClass d.P.label]
    (H : Paths n m) [MeasurableSpace H.past] :
    Measurable (fun z : Config k × Config m × d.P.label × H.past =>
      ENNReal.ofReal (d.mass z.2.2.1 z.2.1 z.1)) :=
  (measured_tag (fun U a V => d.mass a U V) d.mass_meas
    measurable_snd.fst measurable_fst measurable_snd.snd.fst).ennreal_ofReal

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.measuredStep.initial
#print axioms XuGap.MagneticGrid.Centered.measured_tag
#print axioms XuGap.MagneticGrid.Centered.seen.step
#print axioms XuGap.MagneticGrid.Centered.measured_mass

/-!
# Finite reference integration for the exact nested history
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

theorem tag_sum {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype γ] [MeasurableSingletonClass γ] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν]
    (w : α → γ → ℝ) (g : α → β → ℝ≥0∞) (f : α × γ × β → ℝ≥0∞)
    (a : Measurable (fun z : α × γ × β =>
      (ENNReal.ofReal (w z.1 z.2.1) * g z.1 z.2.2) * f z)) :
    (∫⁻ z, (ENNReal.ofReal (w z.1 z.2.1) * g z.1 z.2.2) * f z
      ∂μ.prod (Measure.count.prod ν)) =
    ∫⁻ x, ∑ i, ENNReal.ofReal (w x i) * ∫⁻ y, g x y * f (x,i,y) ∂ν ∂μ := by
  rw [lintegral_prod _ a.aemeasurable]
  apply lintegral_congr
  intro x
  have h : Measurable (fun y : γ × β => ENNReal.ofReal (w x y.1) * g x y.2 * f (x,y)) :=
    a.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_prod _ h.aemeasurable,lintegral_count,tsum_fintype]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

structure historyLaw (H : Paths n m) [MeasurableSpace H.past] where
  ref : Measure H.past
  finite : IsFiniteMeasure ref
  weight : Config m × H.past → ℝ≥0∞
  meas : Measurable weight
  source : Measurable (Function.uncurry H.source)
  eval : ∀ V f, Measurable f → H.take V f = ∫⁻ z, weight (V,z) * f z ∂ref

variable {H : Paths n m} [MeasurableSpace H.past]

def historyLaw.join (a : historyLaw H) (d : Draw m k) [MeasurableSpace d.P.label]
    [MeasurableSingletonClass d.P.label] (D : Layer m k) :
    letI := joinSpace H d D
    historyLaw (H.join d D) := by
  letI := joinSpace H d D
  haveI := a.finite
  let w := fun z : Config k × Config m × d.P.label × H.past =>
    ENNReal.ofReal (d.mass z.2.2.1 z.2.1 z.1) * a.weight (z.2.1,z.2.2.2)
  have hw : Measurable w :=
    (measured_mass d H).mul (a.meas.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd))
  let μ := (linkMeasure m).prod ((Measure.count (α:=d.P.label)).prod a.ref)
  have hs : Measurable (fun z : Config k × Config m × d.P.label × H.past =>
      H.source z.2.1 z.2.2.2) :=
    a.source.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  refine ⟨μ, show IsFiniteMeasure μ by unfold μ; infer_instance,w,hw,hs,?_⟩
  intro V f hf
  have h : Measurable (fun z : Config m × d.P.label × H.past => w (V,z) * f z) :=
    (hw.comp (measurable_const.prodMk measurable_id)).mul hf
  refine Eq.trans ?_ (tag_sum (linkMeasure m) a.ref (fun U i => d.mass i U V)
    (fun U y => a.weight (U,y)) f h).symm
  refine lintegral_congr fun U => sum_congr rfl fun i _ => congrArg (fun x => _ * x) ?_
  exact a.eval U (fun y => f (U,i,y)) (hf.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.tag_sum
