import PhysicalSelection.PhysicalPair
import XuGap.RealSmear

/-! Derive linear readings for all Schwartz smears from the physical
origin form. In particular the charge seed can use the very same data. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ}
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] {K : OriginalU11RawFlux851 (V := U) J}
    {Z : ContinuumFields J.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 J}
    {b : Fin 2 → Module.End ℂ W} {lam : ℂ} {q : Fin 2 → Module.End ℂ W} {c : ℂ}
    {T : ThinAction F (originalFZLowerQ851 b lam c) (originalFZLowerBar851 q c)}

    (R : PhysicalPair C K Z M q c T)

local notation "D" => J.resolution.smooth

include R in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.origin (p : Bool) (x : Momentum) (u v : D) :
    ∃ l : W →ₗ[ℂ] ℂ, ∀ w, originalU06Read851 (M (p,w)) x u v = l w := by
  obtain ⟨l,hl⟩ := R.linear p (J.translate (-x) u) (J.translate (-x) v)
  refine ⟨l,fun w => ?_⟩
  rw [← hl,← originalU06PhysicalPointRead851 Z M R.smear,originalU06Read_zero851]
  rfl

def PhysicalPair.smearMap (R : PhysicalPair C K Z M q c T) (f : SpaceTest) (p : Bool) :
    W →ₗ[ℂ] Module.End ℂ (D) where
  toFun w := originalU06ActualSmear851 (M (p,w)) f
  map_add' a b := by
    apply core_operator_ext
    intro u v
    rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,
      originalU06ActualSmear_sample851,originalU06ActualSmear_sample851,originalU06ActualSmear_sample851]
    change (∫ x, f x * originalU06Read851 (M (p,a+b)) x u v) =
      (∫ x, f x * originalU06Read851 (M (p,a)) x u v) +
      ∫ x, f x * originalU06Read851 (M (p,b)) x u v
    rw [← integral_add (originalU11PointRead_integrable851 J (M (p,a)) f u v)
      (originalU11PointRead_integrable851 J (M (p,b)) f u v)]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨l,hl⟩ := R.origin p x u v
    rw [hl,hl,hl,map_add,mul_add]
  map_smul' z a := by
    apply core_operator_ext
    intro u v
    rw [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,
      originalU06ActualSmear_sample851,originalU06ActualSmear_sample851,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨l,hl⟩ := R.origin p x u v
    change f x * originalU06Read851 (M (p,z • a)) x u v = z * (f x * originalU06Read851 (M (p,a)) x u v)
    rw [hl,hl,map_smul,smul_eq_mul,mul_left_comm]

def PhysicalPair.operators (R : PhysicalPair C K Z M q c T)
    (parity : ∀ i, Z.parity i = i.1)
    (conjugate : ∀ i p w, originalU11PointHeatMatrix851 K (M (p,w))
      (M (!p,originalPrimaryAdjointLabel851 b lam c i w)) p (K.bar i) (K.q i)) :
    ActualOperators8Labels Z :=
  originalU11ActualOperators8Heat851 K Z R.frame (fun p w => M (p,w)) R.smearMap
    (fun _ _ _ => rfl) (fun f p w => (R.smear (p,w) f).symm) parity q b lam c R.ward conjugate

#print axioms XuGap.NativeSchwartz.PhysicalPair.origin
#print axioms XuGap.NativeSchwartz.PhysicalPair.smearMap
#print axioms XuGap.NativeSchwartz.PhysicalPair.operators
end XuGap.NativeSchwartz
