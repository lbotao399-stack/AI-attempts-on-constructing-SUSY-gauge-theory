import XuGap.TuplePlaquette

/-!
# The plaquette in the original unweighted product is exactly Haar

Only the first link is translated. This uses both the distinct
directions and the lower size bound, including for period two.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace XuGap

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem nextSite_distinct (hn : 2 ≤ n) (x : BoxSite n) (i : Fin 4) : nextSite x i ≠ x := by
  haveI : Fact (1 < n) := ⟨hn⟩
  intro h
  have he := congrFun h i
  simp [nextSite] at he

omit [NeZero n] in
theorem squarePath_left (hn : 2 ≤ n) (x : BoxSite n) {i j : Fin 4} (hij : i ≠ j)
    (u : GaugeSU) (U : BoxGauge n) :
    squarePath (Pi.mulSingle (x,i) u * U) x i j = u * squarePath U x i j := by
  simp [squarePath,Pi.mulSingle_apply,hij.symm,nextSite_distinct hn x j,mul_assoc]

theorem group_factor_haar {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (f : G → GaugeSU) (hf : Measurable f) (h : ∀ u : GaugeSU, ∃ g : G, ∀ V, f (g*V) = u*f V) :
    MeasurePreserving f μ linkHaar := by
  haveI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map hf.aemeasurable
  haveI : (μ.map f).IsMulLeftInvariant := by
    constructor
    intro u
    obtain ⟨g,hg⟩ := h u
    have he : (fun v => u*v) ∘ f = f ∘ (fun V => g*V) :=
      funext fun V => (hg V).symm
    rw [Measure.map_map (measurable_const_mul u) hf,he,← Measure.map_map hf
      (measurable_const_mul g),(measurePreserving_mul_left μ g).map_eq]
  refine ⟨hf,?_⟩
  have hm := Measure.haarMeasure_unique (μ.map f) (⊤ : TopologicalSpace.PositiveCompacts GaugeSU)
  change μ.map f = μ.map f Set.univ • linkHaar at hm
  rwa [measure_univ,one_smul] at hm

theorem squarePath_haar (hn : 2 ≤ n) (x : BoxSite n) {i j : Fin 4} (hij : i ≠ j) :
    MeasurePreserving (fun U => squarePath U x i j) (boxHaar n) linkHaar :=
  group_factor_haar _ (squarePath_continuous x i j).measurable
    fun u => ⟨Pi.mulSingle (x,i) u,squarePath_left hn x hij u⟩

end XuGap

#print axioms XuGap.nextSite_distinct
#print axioms XuGap.squarePath_left
#print axioms XuGap.group_factor_haar
#print axioms XuGap.squarePath_haar
