import XuGap.TranslationStable

/-!
# The ordinary translation law uniformly over normalized profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}
variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {P : PointParity R}
variable {U} {a : ι} {g : SpaceTest} {r t : ℝ}
variable (P) (w : StressNormalization C U)
    (hg : HasCompactSupport (⇑g : Momentum → ℂ)) (hk : tsupport g ⊆ localCone r)
    (hr : r < t) (ht : 1 ≤ t)


include w P in
theorem StressNormalization.law (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ t in atTop, StressLaw (w.raised P a g hg)
      (fun j => probeWord (Z.fields.smear a g).act (Z.fields.raisedP j)) t := by
  obtain ⟨b,hb⟩ := cone_of_compact hg
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop b,hookShell_eventual hg]
    with d hd hk hs
  exact (w.raised P a g hg).from_profile hd hs (w.exact_charge P hg hb hk hd a)

include w P in
theorem StressNormalization.ordinary (a : ι) (g : SpaceTest)
    (hg : HasCompactSupport (⇑g : Momentum → ℂ)) :
    ∀ᶠ t in atTop, ∀ (h : ℝ → ℝ) (φ : Spatial → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ φ →
      (∀ b, t < |b| → h b = 0) → (∫ b, h b) = 1 →
      (∀ y, ‖y‖ ≤ 2*t → φ y = 1) → (∀ y, 3*t ≤ ‖y‖ → φ y = 0) →
      ∀ f : HookFn, (∀ x, f.val x = φ (spatialPart x) * h (timePart x)) →
      ∀ j, Commute (C.stressTwo U j 0 f - Z.fields.raisedP j) (Z.fields.smear a g).act := by
  filter_upwards [w.law P a g hg] with t h
  intro u φ hu hφ hs hm ho hz f hf j
  exact probeWord_commute (h u φ hu hφ hs hm ho hz f hf j)

#print axioms XuGap.StressNormalization.law
#print axioms XuGap.StressNormalization.ordinary

end XuGap
