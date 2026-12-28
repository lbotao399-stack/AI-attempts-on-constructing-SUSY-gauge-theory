import D4Bridge.WordMatrix
import D4Bridge.OrdinaryStable

/-! Both sides of the stress Ward comparison admit adjoints on the
smooth domain. The stress side only needs a compact test. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

omit [CompleteSpace H] in
theorem probe_pair {D : Submodule ℂ H} (A : CoreField D) {X Y : Module.End ℂ D}
    (h : CoreAdjoint X Y) : ∃ B, CoreAdjoint (probeWord A.act X) B := by
  have k : CoreAdjoint A.act A.back := A.formal
  exact ⟨_,((h.mul k).sub (k.mul h)).factor Complex.I⟩

theorem stress_pair (κ : ℝ) (j k : Fin 4) {f : HookFn} (hf : HasCompactSupport f.val) :
    ∃ B, CoreAdjoint (stressForm C κ j k f) B := by
  let v := readTwo (fzStress F κ) j k
  let b := chartCore C v f hf
  have h : CoreAdjoint b.act b.back := b.formal
  rw [stressForm,LinearMap.smul_apply,chart_core C _ _ hf,← Cartesian.real_scale]
  exact ⟨_,h.factor _⟩

def stressAction (κ : ℝ) (a : ι) (g : SpaceTest) (j : Fin 4) (R : ℝ) :=
  probeWord (Z.fields.smear a g).act (stressForm C κ j 0 (fixedWindow R))

theorem action_pair (κ : ℝ) (a : ι) (g : SpaceTest) (j : Fin 4) {R : ℝ} (hr : 1 ≤ R) :
    ∃ B, CoreAdjoint (stressAction C κ a g j R) B := by
  obtain ⟨_,hb⟩ := stress_pair C κ j 0 (fixed_compact hr)
  exact probe_pair (Z.fields.smear a g) hb

#print axioms XuGap.NativeSchwartz.probe_pair
#print axioms XuGap.NativeSchwartz.stress_pair
#print axioms XuGap.NativeSchwartz.stressAction
#print axioms XuGap.NativeSchwartz.action_pair
end XuGap.NativeSchwartz
