import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scalar square-integrable functions on arbitrarily many spectral copies

An uncountable sum of measures is used only on measurable sets. All
Bochner integrals involving a generator reduce to a single copy.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap


set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {ι X : Type*} [MeasurableSpace ι] [MeasurableSpace X]

def Compose.copies (μ : ι → Measure X) : Measure (ι × X) :=
  Measure.sum fun i => (μ i).map (Prod.mk i)

open Compose

def Compose.sheet (i : ι) : Set (ι × X) := Prod.fst ⁻¹' {i}

theorem Compose.copies_ae (μ : ι → Measure X) {p : ι × X → Prop}
    (h : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂copies μ, p x) ↔ ∀ i, ∀ᵐ x ∂μ i, p (i,x) := by
  rw [copies,Measure.ae_sum_iff' h]
  exact forall_congr' fun i => ae_map_iff measurable_prodMk_left.aemeasurable h

theorem Compose.section_mem (μ : ι → Measure X) (y : Lp ℂ 2 (copies μ)) (i : ι) :
    MemLp (fun x => y (i,x)) 2 (μ i) :=
  ((Lp.memLp y).mono_measure (Measure.le_sum (fun j => (μ j).map (Prod.mk j)) i)).comp_of_map
    measurable_prodMk_left.aemeasurable

variable [MeasurableSingletonClass ι]

theorem Compose.meas_sheet (i : ι) : MeasurableSet (sheet i : Set (ι × X)) :=
  measurable_fst (measurableSet_singleton i)

theorem Compose.copies_restrict (μ : ι → Measure X) (i : ι) :
    (copies μ).restrict (sheet i) = (μ i).map (Prod.mk i) := by
  ext K hK
  rw [Measure.restrict_apply hK,copies,Measure.sum_apply _ (hK.inter (meas_sheet i)),
    tsum_eq_single i,Measure.map_apply measurable_prodMk_left (hK.inter (meas_sheet i)),
    Measure.map_apply measurable_prodMk_left hK]
  · congr 1
    ext x
    simp [sheet]
  · intro j hj
    rw [Measure.map_apply measurable_prodMk_left (hK.inter (meas_sheet i))]
    have hz : Prod.mk j ⁻¹' (K ∩ sheet i) = ∅ := by ext x; simp [sheet,hj]
    rw [hz,measure_empty]

def Compose.sheetFunction (i : ι) (f : X → ℂ) : ι × X → ℂ :=
  (sheet i).indicator (fun z => f z.2)

theorem Compose.sheet_mem (μ : ι → Measure X) (i : ι) {f : X → ℂ} (hm : Measurable f)
    (hf : MemLp f 2 (μ i)) : MemLp (sheetFunction i f) 2 (copies μ) := by
  rw [sheetFunction,memLp_indicator_iff_restrict (meas_sheet i),copies_restrict]
  exact (memLp_map_measure_iff (hm.comp measurable_snd).aestronglyMeasurable
    measurable_prodMk_left.aemeasurable).mpr hf

theorem Compose.sheet_pairing (μ : ι → Measure X) (i : ι) {f : X → ℂ} (hm : Measurable f)
    (u y : Lp ℂ 2 (copies μ)) (hu : u =ᵐ[copies μ] sheetFunction i f) :
    ⟪u,y⟫_ℂ = ∫ x, ⟪f x,y (i,x)⟫_ℂ ∂μ i := by
  let F (z : ι × X) := ⟪f z.2,y z⟫_ℂ
  have hF : Measurable F := (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    ((hm.comp measurable_snd).prodMk (Lp.stronglyMeasurable y).measurable)
  rw [L2.inner_def]
  have eq : (fun z => ⟪u z,y z⟫_ℂ) =ᵐ[copies μ] (sheet i).indicator F := by
    filter_upwards [hu] with z hz
    rw [hz]
    by_cases h : z ∈ (sheet i : Set (ι × X)) <;> simp [sheetFunction,h,F]
  rw [integral_congr_ae eq,integral_indicator (meas_sheet i),copies_restrict,
    integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable]

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]

def Compose.sheetVector (i : ι) (f : C(X,ℂ)) : Lp ℂ 2 (copies μ) :=
  (sheet_mem μ i f.continuous.measurable
    (f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).toLp _

theorem Compose.sheet_value (i : ι) (f : C(X,ℂ)) :
    sheetVector μ i f =ᵐ[copies μ] sheetFunction i f :=
  MemLp.coeFn_toLp _

theorem Compose.sheet_section (i j : ι) (f : C(X,ℂ)) :
    ∀ᵐ x ∂μ j, sheetVector μ i f (j,x) = sheetFunction i f (j,x) :=
  ae_of_ae_map measurable_prodMk_left.aemeasurable
    (ae_mono (Measure.le_sum (fun l => (μ l).map (Prod.mk l)) j) (sheet_value μ i f))

theorem Compose.sheet_inner (i : ι) (f g : C(X,ℂ)) :
    ⟪sheetVector μ i f,sheetVector μ i g⟫_ℂ = ∫ x, ⟪f x,g x⟫_ℂ ∂μ i := by
  rw [sheet_pairing μ i f.continuous.measurable _ _ (sheet_value μ i f)]
  apply integral_congr_ae
  filter_upwards [sheet_section μ i i g] with x h
  rw [h]
  simp [sheetFunction,sheet]

theorem Compose.sheet_orthogonal {i j : ι} (h : i ≠ j) (f g : C(X,ℂ)) :
    ⟪sheetVector μ i f,sheetVector μ j g⟫_ℂ = 0 := by
  rw [sheet_pairing μ i f.continuous.measurable _ _ (sheet_value μ i f)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [sheet_section μ j i g] with x hx
  rw [hx]
  simp [sheetFunction,sheet,h]

theorem Compose.sheet_total [T2Space X] [∀ i, (μ i).WeaklyRegular] (y : Lp ℂ 2 (copies μ))
    (h : ∀ i f, ⟪sheetVector μ i f,y⟫_ℂ = 0) : y = 0 := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  change ∀ᵐ z ∂copies μ, y z = 0
  refine (copies_ae μ ((Lp.stronglyMeasurable y).measurable (measurableSet_singleton 0))).mpr ?_
  intro i
  let z := (section_mem μ y i).toLp _
  have hz : z =ᵐ[μ i] (fun x => y (i,x)) := (section_mem μ y i).coeFn_toLp
  have z0 : z = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    have dense := ContinuousMap.toLp_denseRange ℂ (μ i) ℂ (p := 2) (by norm_num)
    refine dense.induction_on (p := fun u => ⟪u,z⟫_ℂ = 0) z
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
    intro f
    rw [L2.inner_def,← h i f,sheet_pairing μ i f.continuous.measurable _ _ (sheet_value μ i f)]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ i) f,hz] with x hx hx'
    rw [hx,hx']
  rw [z0] at hz
  exact hz.symm.trans (Lp.coeFn_zero _ _ _)

#print axioms XuGap.Compose.copies_ae
#print axioms XuGap.Compose.section_mem
#print axioms XuGap.Compose.meas_sheet
#print axioms XuGap.Compose.copies_restrict
#print axioms XuGap.Compose.sheet_mem
#print axioms XuGap.Compose.sheet_pairing
#print axioms XuGap.Compose.sheet_value
#print axioms XuGap.Compose.sheet_section
#print axioms XuGap.Compose.sheet_inner
#print axioms XuGap.Compose.sheet_orthogonal
#print axioms XuGap.Compose.sheet_total
end XuGap
