import H1Sampling.Densities
import XuGap.TranslationStable

/-! A fixed local error has a continuous spacetime density on smooth
vectors. The constancy of the wall uses conservation and locality alone. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def wallError (C : MultipletChart Z F) (U : SpinStress V) (j : HookIdx) (t : ℝ) :
    Module.End ℂ J.resolution.smooth :=
  C.stressTwo U j 0 (fixedProfile t) - Z.fields.raisedP j

def errorRead (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) (u v : J.resolution.smooth) : ℂ :=
  ⟪u, probeWord (Z.fields.smear a g).act (wallError C U j t) v⟫_ℂ

theorem errorRead_eq (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) (u v : J.resolution.smooth) :
    errorRead C U a g j t u v =
      ⟪u,C.measuredStress U a g j t v⟫_ℂ -
      ⟪u,probeWord (Z.fields.smear a g).act (Z.fields.raisedP j) v⟫_ℂ := by
  rw [errorRead,wallError,map_sub,LinearMap.sub_apply,inner_sub_right]
  rfl

theorem read_density (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (j : HookIdx)
    {t : ℝ} (ht : 1 ≤ t) (u v : J.resolution.smooth) :
    ∃ f : Momentum → ℂ, Continuous f ∧ ∀ g : SpaceTest, HasCompactSupport ⇑g →
      errorRead C U a g j t u v = Complex.I * (∫ x, g x * f x) := by
  let D := wallError C U j t
  obtain ⟨A,hA⟩ := C.test_back (upperStress U j 0) (fixedProfile_compact ht)
  let D' := A - Z.fields.raisedP j
  have hd : CoreAdjoint D D' := hA.sub (Z.raised_adjoint j)
  have flip (w) : ⟪u,D w⟫_ℂ = ⟪D' u,w⟫_ℂ := by
    have q := congrArg (fun z : ℂ => conj z) (hd w u)
    simpa only [inner_conj_symm] using q
  let M := Z.fields.form a
  refine ⟨fun x => M.read x (D' u) v - M.read x u (D v),
    (M.continuous _ _).sub (M.continuous _ _),?_⟩
  intro g hg
  have hi (w y) : Integrable (fun x => g x * M.read x w y) :=
    (g.continuous.mul (M.continuous w y)).integrable_of_hasCompactSupport hg.mul_right
  change ⟪u,probeWord (Z.fields.smear a g).act D v⟫_ℂ = _
  simp only [probeWord_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.mul_apply,inner_smul_right,inner_sub_right,flip,mul_sub]
  have sample (w y : J.resolution.smooth) :
      ⟪w,(Z.fields.smear a g).act y⟫_ℂ = ∫ x, g x * M.read x w y :=
    Z.fields.sample a g hg w y
  rw [sample,sample,integral_sub (hi _ _) (hi _ _),mul_sub]

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {U : SpinStress V}
    (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)

include P he hd in
theorem local_stability {s t b : ℝ} (ht : 1 ≤ t) (hs : s < t) (hb : t ≤ b)
    (a : ι) {g : SpaceTest} (hg : HasCompactSupport ⇑g) (hk : tsupport g ⊆ localCone s)
    (j : HookIdx) : C.measuredStress U a g j t = C.measuredStress U a g j b := by
  let Y : RaisedStress (Module.End ℂ J.resolution.smooth) (tsupport g) :=
    { T := fun j k => (probeWord (Z.fields.smear a g).act).comp (C.stressTwo U j k)
      conserve := by
        intro j f hf
        simp only [LinearMap.comp_apply,← map_sum,C.test_conservation U hd j hf,map_zero]
      locality := fun j k => (P.stress_local U he j k).probe a g hg }
  exact Y.wall_constant ht hs hk hb j

#print axioms XuGap.NativeSchwartz.wallError
#print axioms XuGap.NativeSchwartz.errorRead
#print axioms XuGap.NativeSchwartz.errorRead_eq
#print axioms XuGap.NativeSchwartz.read_density
#print axioms XuGap.NativeSchwartz.local_stability

end XuGap.NativeSchwartz
