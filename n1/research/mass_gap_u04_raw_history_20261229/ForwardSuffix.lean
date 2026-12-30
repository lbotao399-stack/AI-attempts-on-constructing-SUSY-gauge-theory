import XuGap.ForwardFinite

/-!
# A suffix shared by two measures

A test on the whole sampled record is reduced to the same bounded
test on the retained record, for every finite input measure.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def DualBound (μ ν : Measure X) (ε : ℝ) : Prop :=
  ∀ (f : X → ℂ) (M : ℝ), 0 ≤ M → Measurable f → (∀ x, ‖f x‖ ≤ M) →
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤ M * ε

structure Suffix (K : Measure X → Measure Y) : Prop where
  finite : ∀ μ, IsFiniteMeasure μ → IsFiniteMeasure (K μ)
  reduce : ∀ (f : Y → ℂ) (M : ℝ), Measurable f → (∀ y, ‖f y‖ ≤ M) →
    ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ M) ∧
      ∀ μ, IsFiniteMeasure μ → (∫ y, f y ∂K μ) = ∫ x, g x ∂μ

theorem suffix_id (X : Type) [MeasurableSpace X] : Suffix (id : Measure X → Measure X) :=
  ⟨fun _ h => h,fun f _ hf hb => ⟨f,hf,hb,fun _ _ => rfl⟩⟩

theorem suffix_map {p : X → Y} (hp : Measurable p) :
    Suffix (fun μ => μ.map p) := by
  constructor
  · intro μ hμ
    infer_instance
  · intro f M hf hb
    exact ⟨f ∘ p,hf.comp hp,fun x => hb _,fun _ _ => integral_map hp.aemeasurable
      hf.aestronglyMeasurable⟩

variable {K : Measure X → Measure Y} {L : Measure Y → Measure Z}

theorem Suffix.follow (hk : Suffix K) (hl : Suffix L) : Suffix (L ∘ K) := by
  refine ⟨fun μ h => hl.finite _ (hk.finite μ h),?_⟩
  intro f M hf hb
  obtain ⟨g,hg,hc,h1⟩ := hl.reduce f M hf hb
  obtain ⟨a,ha,hd,h2⟩ := hk.reduce g M hg hc
  exact ⟨a,ha,hd,fun μ h => (h1 _ (hk.finite μ h)).trans (h2 μ h)⟩

theorem Suffix.contract (hk : Suffix K) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (he : DualBound μ ν ε) :
    DualBound (K μ) (K ν) ε := by
  intro f M hm hf hb
  obtain ⟨g,hg,hc,h1⟩ := hk.reduce f M hf hb
  rw [h1 μ inferInstance,h1 ν inferInstance]
  exact he g M hm hg hc

theorem Suffix.retain (hk : Suffix K) {p : Y → X} (hp : Measurable p)
    (h : ∀ μ, (K μ).map p = μ)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} :
    DualBound (K μ) (K ν) ε ↔ DualBound μ ν ε := by
  refine ⟨fun ht => ?_,hk.contract⟩
  haveI := hk.finite μ inferInstance
  haveI := hk.finite ν inferInstance
  simpa only [h] using (suffix_map hp).contract ht

#print axioms XuGap.Forward.DualBound
#print axioms XuGap.Forward.Suffix
#print axioms XuGap.Forward.suffix_id
#print axioms XuGap.Forward.suffix_map
#print axioms XuGap.Forward.Suffix.follow
#print axioms XuGap.Forward.Suffix.contract
#print axioms XuGap.Forward.Suffix.retain

end XuGap.Forward
