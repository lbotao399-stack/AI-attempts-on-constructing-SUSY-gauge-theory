import XuGap.PhysicalStress
import XuGap.FixedWall
import XuGap.WardAdjoint

/-!
# Translation normalization only on finite-energy matrix elements

The input uses a single fixed temporal smearing and spatial walls at
integer radii. The normalization refers to the infinitesimal generators
of the original joint spectrum and the stress tensor in the multiplet.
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


variable (C)

def MultipletChart.measuredStress (U : SpinStress V) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) :=
  probeWord (Z.fields.smear a g).act (C.stressTwo U j 0 (fixedProfile t))

def MultipletChart.translationLimit (U : SpinStress V) : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) →
    ∀ j (d : ℝ), 0 ≤ d → ∀ x y : H,
      Tendsto (fun n : ℕ => ⟪(J.input d).includeBand x,
        C.measuredStress U a g j n ((J.input d).includeBand y)⟫_ℂ) atTop
        (𝓝 ⟪(J.input d).includeBand x,probeWord (Z.fields.smear a g).act
          (Z.fields.raisedP j) ((J.input d).includeBand y)⟫_ℂ)

structure StressNormalization (C : MultipletChart Z F) (U : SpinStress V) : Prop where
  even : ∀ x y, SingleParity F false (U x y)
  div : F.stressConserved U
  charge : C.translationLimit U

variable {C}
variable (w : StressNormalization C U) (P)

def StressNormalization.raised (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    RaisedStress (Module.End ℂ J.resolution.smooth) (tsupport g) where
  T j k := (probeWord (Z.fields.smear a g).act).comp (C.stressTwo U j k)
  conserve j f hf := by
    simp only [LinearMap.comp_apply,← map_sum,C.test_conservation U w.div j hf,map_zero]
  locality j k := (P.stress_local U w.even j k).probe a g hg

variable (C)

omit [MeasurableSpace Λ] in
theorem MultipletChart.measured_back (a : ι) (g : SpaceTest) (j : HookIdx) (ht : 1 ≤ t) :
    ∃ A, CoreAdjoint (C.measuredStress U a g j t) A := by
  obtain ⟨A,e⟩ := C.test_back (upperStress U j 0) (fixedProfile_compact ht)
  exact (show CoreAdjoint _ _ from (Z.fields.smear a g).formal).probe e

#print axioms XuGap.MultipletChart.measured_back

end XuGap
