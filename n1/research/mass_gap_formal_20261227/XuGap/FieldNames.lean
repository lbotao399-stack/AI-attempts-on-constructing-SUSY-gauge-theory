import XuGap.WardSpin
import XuGap.ChartAssembly

/-!
# A homogeneous point name for each generating field

Names allow duplicate labels. Only compact-test equalities are used.
All new smeared operators retain the original support.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}


def MultipletChart.exhausts : Prop :=
  ∀ i : ι, ∃ a : V, ∀ f : SpaceTest, HasCompactSupport ⇑f →
    C.readTest (Z.fields.parity i) f a = (Z.fields.smear i f).act

theorem MultipletChart.test_in_span (p : Bool) (v : V) {O : Set Momentum}
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (hs : tsupport g ⊆ O) :
    C.readTest p g v ∈ Submodule.span ℂ (CoreField.act '' Z.fields.fields O) := by
  have hv : C.readTest p g v = (Z.fields.smear (C.label p v) g).act := C.sample g hg p v
  rw [hv]
  exact Submodule.subset_span ⟨_,⟨C.label p v,g,hg,hs,rfl⟩,rfl⟩

theorem MultipletChart.ward_span (z : ℂ) (p : Bool) (v : V) {O : Set Momentum}
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (hs : tsupport g ⊆ O) :
    gradedDiff (Z.fields.susy.spin z) (C.readTest p g v) p ∈
      Submodule.span ℂ (CoreField.act '' Z.fields.fields O) := by
  let L := Submodule.span ℂ (CoreField.act '' Z.fields.fields O)
  have h (u : V) : C.readTest (!p) g u ∈ L := C.test_in_span _ _ hg hs
  have ha : descentPhase • gradedDiff (Z.fields.susy.spin z) (C.readTest p g v) p ∈ L := by
    rw [Z.fields.susy.ward_combination,← C.readQ,← C.readQ,← C.readBar,← C.readBar]
    exact L.add_mem (L.add_mem (h _) (L.smul_mem _ (h _)))
      (L.add_mem (h _) (L.smul_mem _ (h _)))
  have hn : descentPhase ≠ 0 := Complex.exp_ne_zero _
  simpa only [inv_smul_smul₀ hn] using L.smul_mem descentPhase⁻¹ ha

variable {C}

theorem MultipletChart.exhausts.ward (h : C.exhausts) : WardLocality Z.fields := by
  intro z O i g hg hs
  obtain ⟨a,ha⟩ := h i
  rw [← ha g hg]
  exact C.ward_span z _ _ hg hs

#print axioms XuGap.MultipletChart.test_in_span
#print axioms XuGap.MultipletChart.ward_span
#print axioms XuGap.MultipletChart.exhausts.ward

end XuGap
