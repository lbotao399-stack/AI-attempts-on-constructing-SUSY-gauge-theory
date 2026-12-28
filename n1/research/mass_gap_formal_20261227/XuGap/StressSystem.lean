import XuGap.StressWindow

/-!
# Stress and axial densities before taking any commutator

All three distributions act on one smooth domain. Conservation,
antisymmetry, the ordinary stress normalization and the weak hook
identity concern these same densities, independent of the probe.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)


abbrev Density (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  HookFn →ₗ[ℝ] Module.End ℂ V

def ContinuumFields.densityLocal (T : Density R.smooth) : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) → ∀ f : HookFn,
    HasCompactSupport f.val → apart (tsupport f.val) (tsupport g) →
      Commute (T f) (F.smear a g).act

def dualDivergence {V : Type*} [AddCommGroup V] [Module ℂ V]
    (J : HookIdx → HookIdx → HookIdx → Density V) (j k : HookIdx) : Density V :=
  -∑ m, (J j k m).comp (hookD m)

structure StressSystem (i : TripleIndex → ι) where
  T : HookIdx → HookIdx → Density R.smooth
  J : HookIdx → HookIdx → HookIdx → Density R.smooth
  c : ℝ
  conserve : ∀ j (f : HookFn), HasCompactSupport f.val → ∑ k, T j k (hookD k f) = 0
  localT : ∀ j k, F.densityLocal (T j k)
  localJ : ∀ j k m, F.densityLocal (J j k m)
  exchange : ∀ j k m, J j k m = -J m k j
  last : ∀ j k m, J j k m = -J j m k
  identity : ∀ f : HookIdx → HookIdx → HookIdx → HookFn, IsHook f →
    (∀ j k l, HasCompactSupport (f j k l).val) →
    (∑ j, ∑ k, ∑ l, tensorWeight j k l • F.tensors i (j,k,l) (f j k l)) =
      (∑ k, ∑ l, T k l (∑ j, hookSign j • hookD j (f j k l))) +
      c • (∑ j, ∑ k, dualDivergence J j k (∑ l, hookSign l • hookD l (f j k l)))
  ordinary : ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) → ∀ᶠ r in atTop,
    ∀ (h : ℝ → ℝ) (φ : Spatial → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ φ →
      (∀ t, r < |t| → h t = 0) → (∫ t, h t) = 1 →
      (∀ y, ‖y‖ ≤ 2*r → φ y = 1) → (∀ y, 3*r ≤ ‖y‖ → φ y = 0) →
      ∀ f : HookFn, (∀ x, f.val x = φ (spatialPart x) * h (timePart x)) →
      ∀ j, Commute (T j 0 f - F.raisedP j) (F.smear a g).act

variable {F} {i : TripleIndex → ι} (W : StressSystem F i)

theorem ContinuumFields.densityLocal.probe {T : Density R.smooth}
    (ht : F.densityLocal T) (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    BoundaryLocal (tsupport g) ((probeWord (F.smear a g).act).comp T) := by
  intro f hf hs
  rw [LinearMap.comp_apply,probeWord_apply,(ht a g hg f hf hs).eq,sub_self,smul_zero]

def StressSystem.probeT (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    RaisedStress (Module.End ℂ R.smooth) (tsupport g) where
  T j k := (probeWord (F.smear a g).act).comp (W.T j k)
  conserve j f hf := by
    simp only [LinearMap.comp_apply,← map_sum,W.conserve j f hf,map_zero]
  locality j k := (W.localT j k).probe a g hg

def StressSystem.probeJ (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    DualCurrent (Module.End ℂ R.smooth) (tsupport g) where
  form j k m := (probeWord (F.smear a g).act).comp (W.J j k m)
  exchange j k m := by rw [W.exchange,LinearMap.comp_neg]
  last j k m := by rw [W.last,LinearMap.comp_neg]
  locality j k m := (W.localJ j k m).probe a g hg

theorem StressSystem.probeF (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g)
    (j k : HookIdx) (f : HookFn) :
    (W.probeJ a g hg).F j k f =
      probeWord (F.smear a g).act (dualDivergence W.J j k f) := by
  rw [DualCurrent.eval,dualDivergence,LinearMap.neg_apply,LinearMap.sum_apply,map_neg,map_sum]
  rfl

theorem StressSystem.weak (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    WeakHook (fun p => (probeWord (F.smear a g).act).comp (F.tensors i p))
      (W.probeT a g hg) (W.probeJ a g hg) W.c := by
  intro f hf hc
  have h := congrArg (probeWord (F.smear a g).act) (W.identity f hf hc)
  simp only [map_add,map_smul,map_sum] at h
  simp only [W.probeF,probeT,LinearMap.comp_apply,map_sum,map_smul]
  exact h

theorem StressSystem.stress_law (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ r in atTop, StressLaw (W.probeT a g hg)
      (fun j => probeWord (F.smear a g).act (F.raisedP j)) r := by
  filter_upwards [W.ordinary a g hg] with r h
  intro u φ hu hφ ht hm ho hz f hf j
  change probeWord _ (W.T j 0 f) = probeWord _ _
  rw [← sub_eq_zero,← map_sub,probeWord_apply,(h u φ hu hφ ht hm ho hz f hf j).eq,
    sub_self,smul_zero]

include W in
theorem StressSystem.inputs : F.stressInputs i :=
  fun a g hg => ⟨tsupport g,W.probeT a g hg,W.probeJ a g hg,W.c,hg,
    W.weak a g hg,W.stress_law a g hg⟩

#print axioms XuGap.ContinuumFields.densityLocal.probe
#print axioms XuGap.StressSystem.probeF
#print axioms XuGap.StressSystem.weak
#print axioms XuGap.StressSystem.stress_law
#print axioms XuGap.StressSystem.inputs

end XuGap
