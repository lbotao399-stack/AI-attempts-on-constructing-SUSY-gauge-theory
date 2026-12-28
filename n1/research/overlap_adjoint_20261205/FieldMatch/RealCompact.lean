import CompactSplit
import XuGap.PointEvaluation

/-!
# The compact real chart and its zero test
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

theorem hook_ext {f g : Hook.S} (h : ∀ x, f.val x = g.val x) : f = g :=
  @Subtype.ext (Hook.X → ℝ) (fun u => u ∈ Hook.smooth) f g (funext h)

def compactLift (f : Hook.S) (hf : HasCompactSupport f.val) : SpaceTest :=
  compactSchwartz (f := fun w => (f.val (coordinates w) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((hookTests.smooth f).comp coordinates.contDiff))
    ((hf.comp_homeomorph coordinates.toHomeomorph).comp_left (g := Complex.ofReal) (by simp))

theorem lifted_support {f : Hook.S} (hf : HasCompactSupport f.val) :
    HasCompactSupport ⇑(compactLift f hf) :=
  (hf.comp_homeomorph coordinates.toHomeomorph).comp_left (g := Complex.ofReal) (by simp)

theorem lifted_parts {f : Hook.S} (hf : HasCompactSupport f.val) :
    testPart Complex.reCLM (compactLift f hf) = f ∧
    testPart Complex.imCLM (compactLift f hf) = 0 := by
  constructor
  · apply hook_ext
    intro x
    change (f.val (coordinates (coordinates.symm x)) : ℂ).re = f.val x
    rw [ContinuousLinearEquiv.apply_symm_apply,Complex.ofReal_re]
  · apply hook_ext
    intro x
    exact Complex.ofReal_im (f.val (coordinates (coordinates.symm x)))

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {encode : Hook.S → τ}

theorem zero_test (split : splitTests C encode) (p : Bool) (v : V) :
    F.smear (encode 0) p v = 0 := by
  have hf : HasCompactSupport ⇑(0 : SpaceTest) := HasCompactSupport.zero
  have h (l : ℂ →L[ℝ] ℝ) : testPart l 0 = 0 := hook_ext fun _ => map_zero l
  have b : C.readTest p 0 v = 0 := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have k : C.readTest p 0 v = (Z.fields.smear (C.label p v) 0).act := C.sample 0 hf p v
    rw [k,LinearMap.zero_apply,inner_zero_right]
    change ⟪(x:H),((Z.fields.smear (C.label p v) 0).act y:H)⟫_ℂ = _
    rw [Z.fields.sample (C.label p v) _ hf]
    simp
  rw [MultipletChart.readTest,split _ hf,h,h,LinearMap.add_apply,LinearMap.smul_apply] at b
  have e : (1 + Complex.I) • F.smear (encode 0) p v = 0 := by rw [add_smul,one_smul,b]
  exact (smul_eq_zero.mp e).resolve_left (by
    intro k
    have q := congrArg Complex.re k
    norm_num at q)

theorem real_read (split : splitTests C encode) {f : Hook.S} (hf : HasCompactSupport f.val)
    (p : Bool) (v : V) :
    C.readTest p (compactLift f hf) v = F.smear (encode f) p v := by
  rw [MultipletChart.readTest,split _ (lifted_support hf),(lifted_parts hf).1,
    (lifted_parts hf).2,LinearMap.add_apply,LinearMap.smul_apply,zero_test split,
    smul_zero,add_zero]

theorem real_integral (split : splitTests C encode) {f : Hook.S}
    (hf : HasCompactSupport f.val) (p : Bool) (v : V) (x y : J.resolution.smooth) :
    ⟪x,F.smear (encode f) p v y⟫_ℂ =
      ∫ t, (f.val t : ℂ) * (Z.fields.form (C.label p v)).read (coordinates.symm t) x y := by
  have k : C.readTest p (compactLift f hf) v =
      (Z.fields.smear (C.label p v) (compactLift f hf)).act :=
    C.sample _ (lifted_support hf) p v
  rw [← real_read split hf,k]
  change ⟪(x:H),((Z.fields.smear (C.label p v) (compactLift f hf)).act y:H)⟫_ℂ = _
  rw [Z.fields.sample (C.label p v) _ (lifted_support hf),
    ← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp'
      (fun t => (f.val t : ℂ) * (Z.fields.form (C.label p v)).read (coordinates.symm t) x y)]
  apply integral_congr_ae
  filter_upwards with w
  change (f.val (coordinates w) : ℂ) * _ =
    (f.val (coordinates w) : ℂ) * (Z.fields.form (C.label p v)).read
      (coordinates.symm (coordinates w)) x y
  rw [ContinuousLinearEquiv.symm_apply_apply]

#print axioms XuGap.EnergyUnits.hook_ext
#print axioms XuGap.EnergyUnits.lifted_support
#print axioms XuGap.EnergyUnits.lifted_parts
#print axioms XuGap.EnergyUnits.zero_test
#print axioms XuGap.EnergyUnits.real_read
#print axioms XuGap.EnergyUnits.real_integral
end EnergyUnits
end XuGap
