import EnergyGraphPowers
import ActualWordFlow
import CompactCore
/-! The actual canonical positive joint-test words, not just a generic
dense vector, admit a positive heat preimage if their supports are compact. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace SchwartzMap
open Filter Set Paper.CanonicalOS Step19Prep.Generator Step19Prep.Spectral
open Step18.Canonical Step19Prep.Actual
namespace Step19Prep.HeatCore

/-- The strict half support has a genuine compact margin, so the test
can move a positive distance *backwards* without crossing the plane. -/
theorem compact_backward_time {axis : Fin 4} {u : ℝ}
    (w : CompactHalfWord axis u) :
    ∃ s : ℝ≥0, 0<s ∧ ∃ z : CompactHalfWord axis u, timeShift s z.val=w.val := by
  obtain ⟨δ,hδ,hm⟩ := compact_positive_margin w.val.val axis u w.val.property w.property
  let s : ℝ≥0 := ⟨δ/2,by positivity⟩
  let v := timeVector axis s
  have hp : (w.val.val.translate (-v)).Positive axis u := by
    intro x hx j
    have hh : (fun i => x i-(-v)) ∈ tsupport w.val.val.test := by
      change x ∈ tsupport (fun y : Configuration w.val.val.length => w.val.val.test (fun i=>y i-(-v))) at hx
      exact tsupport_comp_subset_preimage w.val.val.test
        (f:=fun y : Configuration w.val.val.length=>fun i=>y i-(-v)) (by fun_prop) hx
    have he := hm _ hh j
    simp only [PiLp.sub_apply,PiLp.neg_apply,v,timeVector_axis] at he
    change u+δ≤x j axis-(-(δ/2)) at he
    linarith
  let z : CompactHalfWord axis u :=
    ⟨⟨w.val.val.translate (-v),hp⟩,translateTest_hasCompactSupport (-v) _ w.property⟩
  refine ⟨s,by exact_mod_cast (show (0:ℝ)<δ/2 by positivity),z,?_⟩
  apply Subtype.ext
  change (w.val.val.translate (-v)).translate v=w.val.val
  rw [Word.translate_add,add_neg_cancel,Word.translate_zero]

variable {axis : Fin 4} {u : ℝ}
variable {K : HalfWord axis u→HalfWord axis u→ℂ}
variable {G : YM.Kernel.Gram K}
variable {h : CorrelationInput axis u K}
variable (F : TranslationFlow G h.translations)

theorem compact_plant_heat (w : CompactHalfWord axis u) :
    ∃ s : ℝ≥0,0<s ∧ ∃ z : CompactHalfWord axis u,
      F.E s (G.plant z.val)=G.plant w.val := by
  obtain ⟨s,hs,z,hz⟩ := compact_backward_time w
  exact ⟨s,hs,z,(F.time_on_word s z.val).trans (congrArg G.plant hz)⟩

/-- Every actual compact strict-half plant vector lies in every literal
H graph power. Coinciding coordinates and the empty word are allowed. -/
theorem compact_plant_smooth (w : CompactHalfWord axis u) :
    G.plant w.val∈energySmoothDomain F := by
  obtain ⟨s,hs,z,hz⟩ := compact_plant_heat F w
  rw [←hz]
  exact heat_mem_smooth F s hs (G.plant z.val)

theorem compact_plant_graph_bound (w : CompactHalfWord axis u) :
    ∃ s : ℝ≥0,0<s ∧ ∃ z : CompactHalfWord axis u,
      F.E s (G.plant z.val)=G.plant w.val ∧
      ∀ n : ℕ, ∃ x : (energyPower F n).domain,(x:G.H)=G.plant w.val ∧
        ‖energyPower F n x‖≤((n.factorial:ℝ)/(s:ℝ)^n)*‖G.plant z.val‖ := by
  obtain ⟨s,hs,z,hz⟩ := compact_plant_heat F w
  refine ⟨s,hs,z,hz,fun n=>?_⟩
  obtain ⟨x,hx,he⟩ := heat_power_graph F s hs n (G.plant z.val)
  refine ⟨x,hx.trans hz,?_⟩
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (heatPower_norm F (by exact_mod_cast hs) n) (norm_nonneg _))

def compactPlantSpan : Submodule ℂ G.H :=
  Submodule.span ℂ (Set.range (fun w : CompactHalfWord axis u=>G.plant w.val))

theorem compactPlant_mem_span (w : CompactHalfWord axis u) :
    G.plant w.val∈compactPlantSpan (G:=G) :=
  Submodule.subset_span ⟨w,rfl⟩

theorem compactPlantSpan_smooth :
    compactPlantSpan (G:=G)≤energySmoothDomain F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact compact_plant_smooth F w

/-- The compact word span itself, not just its closure, is stable
under the positive Euclidean-time flow. -/
theorem compactPlantSpan_time (t : ℝ≥0) :
    compactPlantSpan (G:=G)≤(compactPlantSpan (G:=G)).comap (F.E t).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  change F.E t (G.plant w.val)∈compactPlantSpan (G:=G)
  rw [F.time_on_word]
  exact compactPlant_mem_span (w.translateNonnegative (timeVector axis t) (by simp))

end Step19Prep.HeatCore
