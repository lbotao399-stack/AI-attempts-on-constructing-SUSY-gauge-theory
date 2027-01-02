import Su2Exchange.Taylor

/-! Factor the exponent in the actual gauge density. All cutoff and Jacobian factors remain in the equality. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def translateField (V : Config n) (v : Remaining n → Four) :=
  fun e => asFour (baseFree V e) + v e

def radialFactor (β : ℝ) (w : Remaining n → Four) :=
  ∏ e, (shellIntegral β)⁻¹ * cushion ‖w e‖

def faceFactor (β : ℝ) (U : Config n) (y : Site n) (μ ν : Fin 4) :=
  if μ < ν then Real.exp β * collar (plaquette U y μ ν) else 1

def fullCollar (β : ℝ) (U : Config n) :=
  ∏ y, ∏ μ, ∏ ν, faceFactor β U y μ ν

def prefactor (β : ℝ) (V : Config n) (v : Remaining n → Four) :=
  radialFactor β (translateField V v) * boxWeight V (translateField V v) *
    fullCollar β (slice V (centeredField V v))

omit [NeZero n] in
theorem radial_factor (β : ℝ) (w : Remaining n → Four) :
    radialWeight β w = radialFactor β w * Real.exp (-(β/4)*∑ e, (‖w e‖ - 1)^2) := by
  simp only [radialWeight,shellProb,shellWeight,radialFactor,mul_sum,Real.exp_sum,
    ← mul_assoc,prod_mul_distrib]

theorem single_factor (β : ℝ) (U : Config n) (y : Site n) (μ ν : Fin 4) :
    (if μ < ν then plaquetteWeight β (plaquette U y μ ν) else 1) =
      faceFactor β U y μ ν * Real.exp (-(β/4)*actionAt U y μ ν) := by
  rw [faceFactor,actionAt]
  split_ifs
  · rw [plaquetteWeight,mul_right_comm (Real.exp β),← Real.exp_add]
    rw [show β + -(β/4) * (2 * (2 - traceReal (plaquette U y μ ν))) =
      β/2 * traceReal (plaquette U y μ ν) by ring]
  simp

theorem gauge_factor (β : ℝ) (U : Config (n*3)) :
    gaugeDensity β U =
      fullCollar β U * Real.exp (-(β/4)*∑ x, cellAction U x) := by
  have h : (∑ y, ∑ μ, ∑ ν, actionAt U y μ ν) = ∑ x, cellAction U x := by
    rw [← (cells n).sum_comp,Fintype.sum_prod_type]
    rfl
  rw [gaugeDensity,fullCollar,← h]
  simp only [single_factor,mul_sum,Real.exp_sum,prod_mul_distrib]

theorem physical_exponent (β : ℝ) (V : Config n) (v : Remaining n → Four) :
    gaugeChartWeight β V (translateField V v) =
      prefactor β V v * Real.exp (-(β/4) * exactEnergy V v) := by
  rw [gaugeChartWeight,prefactor,radial_factor,gauge_factor,exactEnergy,mul_add,Real.exp_add]
  unfold centeredField translateField
  ring

theorem physical_integral (β : ℝ) (V : Config n) {F : (Remaining n → SU2) → ℂ}
    (hF : Continuous F) :
    (∫ v, ((prefactor β V v * Real.exp (-(β/4) * exactEnergy V v) : ℝ):ℂ) *
        F (centeredField V v)) =
      ∫ y, (gaugeDensity β (slice V y):ℂ) * F y ∂productHaar (Remaining n) := by
  simp_rw [← physical_exponent]
  let f := fun w => (gaugeChartWeight β V w:ℂ) * F (chartField V w)
  exact (integral_add_left_eq_self f (fun e => asFour (baseFree V e))).trans (chart_integral β V hF).2

end XuGap.Su2Construction.Exchange
end

/-! Retain the tree coordinates for gauge-dependent insertions. The transformation has an explicit left inverse on every original field. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def retainTree (V : Config n) (w : Block.Fiber n) : (Trunk n → SU2) × (Remaining n → SU2) :=
  (((branches n) w).1,flatten V w)

def restore (V : Config n) (q : (Trunk n → SU2) × (Remaining n → SU2)) :=
  SeaRoots.gauge (frameOf V q.1)⁻¹ (slice V q.2)

theorem retainTree_law (V : Config n) :
    MeasurePreserving (retainTree V) (fiberHaar n)
      ((productHaar (Trunk n)).prod (productHaar (Remaining n))) := by
  have hm : Measurable (Function.uncurry (rotate V)) := by
    apply measurable_pi_lambda
    intro i
    have ht (x : Site (n*3)) :
        Measurable (fun z : (Trunk n → SU2) × (Remaining n → SU2) => frameOf V z.1 x) :=
      (measurable_pi_apply x).comp ((frame_measurable V).comp measurable_fst)
    exact ((ht _).mul ((measurable_pi_apply i).comp measurable_snd)).mul (ht _).inv
  exact ((MeasurePreserving.id (productHaar (Trunk n))).skew_product hm
    (Eventually.of_forall fun z => (rotate_haar V z).map_eq)).comp (branch_preserves n)

theorem restore_retainTree (V : Config n) (w : Block.Fiber n) :
    restore V (retainTree V w) = rebuild V w := by
  rw [restore,retainTree,original_frame,slice,flattened]
  funext i
  simp only [SeaRoots.gauge,Pi.inv_apply,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  rw [inv_mul_cancel_left]

omit [NeZero n] in
theorem join_continuous (n : ℕ) :
    Continuous (fun z : Trunk n → SU2 => (branches n).symm (z,1)) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ forest n
  · have h (z : Trunk n → SU2) : (branches n).symm (z,1) e = z ⟨e,he⟩ :=
      congrArg (fun p => p.1 ⟨e,he⟩) ((branches n).apply_symm_apply (z,1))
    simp_rw [h]
    exact continuous_apply _
  have h (z : Trunk n → SU2) : (branches n).symm (z,1) e = 1 :=
    congrArg (fun p => p.2 ⟨e,he⟩) ((branches n).apply_symm_apply (z,1))
  simp_rw [h]
  exact continuous_const

theorem restore_continuous (V : Config n) : Continuous (restore V) := by
  have h : Continuous (frameOf V) := (transport_continuous n).comp
    ((rebuild_continuous n).comp ((join_continuous n).prodMk continuous_const))
  apply continuous_pi
  intro i
  have ht (x : Site (n*3)) : Continuous
      (fun q : (Trunk n → SU2) × (Remaining n → SU2) => frameOf V q.1 x) :=
    (continuous_apply x).comp (h.comp continuous_fst)
  exact ((ht _).inv.mul ((continuous_apply i).comp
    ((slice_continuous V).comp continuous_snd))).mul (ht _).inv.inv

end XuGap.Su2Construction.Exchange
end

/-! Keep the independent tree Haar factor and the full original measure for arbitrary Borel insertions. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


abbrev TreeSpace (n : ℕ) := (Trunk n → SU2) × (Remaining n → Four)

def treeMeasure (n : ℕ) : Measure (TreeSpace n) := (productHaar (Trunk n)).prod volume

def liftRaw (V : Config n) (q : TreeSpace n) :=
  restore V (q.1,vectorField q.2)

def liftChart (V : Config n) (q : TreeSpace n) :=
  restore V (q.1,chartField V q.2)

def hardField (V : Config n) : Measure (Config (n*3)) :=
  (fiberHaar n).map (rebuild V)

omit [NeZero n] in
theorem rebuild_measurable (V : Config n) : Measurable (rebuild V) :=
  ((rebuild_continuous n).comp (continuous_id.prodMk (continuous_const (y:=V)))).measurable

theorem raw_measure (β : ℝ) (V : Config n) :
    MeasurePreserving (liftRaw V) (weighted (treeMeasure n) (fun q => radialWeight β q.2))
      (hardField V) := by
  have h : MeasurePreserving (restore V)
      ((productHaar (Trunk n)).prod (productHaar (Remaining n))) (hardField V) := by
    refine ⟨(restore_continuous V).measurable,?_⟩
    rw [← (retainTree_law V).map_eq,Measure.map_map (restore_continuous V).measurable
      (retainTree_law V).measurable]
    exact Measure.map_congr (Eventually.of_forall (restore_retainTree V))
  haveI : SFinite (weighted volume (radialWeight (n:=n) β)) := by
    rw [← radial_product]
    unfold reference
    infer_instance
  have H := h.comp ((MeasurePreserving.id (productHaar (Trunk n))).prod (vector_haar β n))
  rw [weighted,prod_withDensity_right (radial_cont β n).measurable.ennreal_ofReal] at H
  exact H

theorem raw_weight (β : ℝ) (V : Config n) (F : Config (n*3) → ℂ) (q : TreeSpace n) :
    (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q) =
    (radialWeight β q.2:ℂ) * ((gaugeDensity β (liftRaw V q):ℂ) * F (liftRaw V q)) := by
  have h := guarded_law β V q.2 (fun y => F (restore V (q.1,y)))
  unfold liftChart liftRaw gaugeChartWeight
  rw [h,Complex.ofReal_mul,mul_assoc]
  unfold restore
  rw [invariant_density]

theorem chart_borel (β : ℝ) (V : Config n) {F : Config (n*3) → ℂ} (hF : Measurable (fun U => (gaugeDensity β U:ℂ) * F U))
    (hI : Integrable (fun w => (gaugeDensity β (rebuild V w):ℂ) * F (rebuild V w)) (fiberHaar n)) :
    Integrable (fun q => (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q)) (treeMeasure n) ∧
    (∫ q, (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q) ∂treeMeasure n) =
      ∫ w, (gaugeDensity β (rebuild V w):ℂ) * F (rebuild V w) ∂fiberHaar n := by
  let G := fun U : Config (n*3) => (gaugeDensity β U:ℂ) * F U
  have hg : Measurable G := hF
  have hV : MeasurePreserving (rebuild V) (fiberHaar n) (hardField V) :=
    ⟨rebuild_measurable V,rfl⟩
  have hi : Integrable G (hardField V) := (hV.integrable_comp hg.aestronglyMeasurable).mp hI
  have H := raw_measure β V
  have ha : Measurable (fun q : TreeSpace n => radialWeight β q.2) :=
    (radial_cont β n).measurable.comp measurable_snd
  have h := push_test ha (fun q => radial_pos β q.2)
    (hg.comp H.measurable) ((H.integrable_comp hg.aestronglyMeasurable).mpr hi)
  simp_rw [raw_weight]
  refine ⟨h.1,h.2.trans ?_⟩
  change (∫ q, G (liftRaw V q) ∂_) = ∫ w, G (rebuild V w) ∂_
  rw [← integral_map H.measurable.aemeasurable hg.aestronglyMeasurable,H.map_eq,
    hardField,integral_map (rebuild_measurable V).aemeasurable hg.aestronglyMeasurable]

end XuGap.Su2Construction.Exchange
end

/-! Equality for each component of every source before normalization, without imposing gauge invariance. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def treeShift (V : Config n) (q : TreeSpace n) : TreeSpace n :=
  (q.1,translateField V q.2)

def sourceField (V : Config n) (q : TreeSpace n) := liftChart V (treeShift V q)

def sourceWeight (β : ℝ) (V : Config n) (q : TreeSpace n) :=
  prefactor β V q.2 * Real.exp (-(β/4) * exactEnergy V q.2)

def readChart (β : ℝ) (V : Config n) (F : Config (n*3) → ℂ) (q : TreeSpace n) :=
  (sourceWeight β V q:ℂ) * F (sourceField V q)

omit [NeZero n] in
theorem shift_preserves (V : Config n) :
    MeasurePreserving (treeShift V) (treeMeasure n) (treeMeasure n) :=
  (MeasurePreserving.id (productHaar (Trunk n))).prod
    (measurePreserving_add_left volume (fun e => asFour (baseFree V e)))

theorem chart_exact (β : ℝ) (V : Config n) {F : Config (n*3) → ℂ}
    (hF : Block.Bounded (n*3) (fun U => (gaugeDensity β U:ℂ) * F U)) :
    Integrable (readChart β V F) (treeMeasure n) ∧
    (∫ q, readChart β V F q ∂treeMeasure n) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * F U) V := by
  have hb := chart_borel β V hF.1 (hF.slice V)
  have H := shift_preserves V
  let G := fun q : TreeSpace n => (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q)
  have hg : Integrable G (treeMeasure n) := hb.1
  have he : readChart β V F = G ∘ treeShift V := by
    funext q
    simp only [readChart,sourceWeight,sourceField,Function.comp_apply,G,treeShift,physical_exponent]
  rw [he]
  refine ⟨(H.integrable_comp hg.aestronglyMeasurable).mpr hg,Eq.trans ?_ hb.2⟩
  have heq := integral_map H.measurable.aemeasurable (f:=G)
    (show AEStronglyMeasurable G ((treeMeasure n).map (treeShift V)) by
      rw [H.map_eq]
      exact hg.aestronglyMeasurable)
  rw [H.map_eq] at heq
  exact heq.symm

open Joint Scalar Schur

theorem retained_chart (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (f : Ket (Slot n)) :
    f (polynomial e hm β V) =
      ∫ q, readChart β V (fun U => vacuumFactor U m * f (Joint.weight (responseMatrix β m U))) q
        ∂treeMeasure n := by
  have hb := (image_observable e hm β).read (fun _ => f)
    (fun _ => bounded_continuous continuous_const)
  have he : (fun U : Config (n*3) => (gaugeDensity β U:ℂ) *
      (vacuumFactor U m * f (Joint.weight (responseMatrix β m U)))) =
      fun U => f (gaugeImage β m U 1) := by
    funext U
    rw [image_one e hm,map_smul,smul_eq_mul,density_real e hm,mul_assoc]
  have h := chart_exact β V (F:=fun U => vacuumFactor U m * f (Joint.weight (responseMatrix β m U)))
    (by rw [he]; exact hb)
  rw [h.2,he]
  exact integrate_apply (image_observable e hm β) V f

theorem physical_word_chart (β m : ℝ) (V : Config n) (k : ℕ)
    {f : Config (n*3) → Fin k → Slot (n*3) → ℂ} (hf : Continuous f)
    {g : Config (n*3) → ℂ} (hg : Block.Bounded (n*3) g) :
    Integrable (readChart β V (fun U => fieldWord U m k (f U) * g U)) (treeMeasure n) ∧
    (∫ q, readChart β V (fun U => fieldWord U m k (f U) * g U) q ∂treeMeasure n) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * (fieldWord U m k (f U) * g U)) V := by
  have h : Continuous (fun U => (gaugeDensity β U:ℂ) * fieldWord U m k (f U)) :=
    ActualU1SourceWellDefinedU01.actual_weighted_word_continuous β m k f hf
      (ActualU1AdmittedPolarityU01.actual_slack_admitted β)
  apply chart_exact
  simp_rw [← mul_assoc]
  exact (bounded_continuous h).mul hg

end XuGap.Su2Construction.Exchange
end
