import PhysicalSelection.HeatBandWard
import PhysicalSelection.PhysicalPair
import CommonRing.OriginLinear

/-! Complex linearity in an arbitrary physical label on each selected
component follows from the simultaneous linear read of the closed algebra.
No union of null sets over labels is taken. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3900000
set_option maxRecDepth 6000

variable {H K W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    (C : ActualRNClosureSpectrum S B v r hMem)
    (M : W → OriginalU06HeatFamily851 S) (N : W → OriginalU06HeatFamily851 C.spectrum)
    (read : ∀ w n, OriginalRNReadEq851 B C.R ((M w).matrix (originalU06Height851 n))
      ((N w).matrix (originalU06Height851 n)))
    (add : ∀ a b t, 0 < t → (M (a+b)).matrix t = (M a).matrix t + (M b).matrix t)
    (smul : ∀ a (z : ℂ) t, 0 < t → (M (z • a)).matrix t = z • (M a).matrix t)
local notation "D" => C.spectrum.resolution

include read add smul in
theorem selected_linear (j k : ℕ) (x y : K) :
    ∃ l : W →ₗ[ℂ] ℂ, ∀ a, ⟪(D).band j x,(originalU06RNPointRegister851 (N a)).form.block 0 j k
      ((D).band k y)⟫_ℂ = l a := by
  let f := fun a => ⟪(D).band j x,(originalU06RNPointRegister851 (N a)).form.block 0 j k
    ((D).band k y)⟫_ℂ
  have limit (a : W) : Tendsto (fun n => ⟪(D).band j x,(N a).matrix (originalWordHeatTime851 n)
      ((D).band k y)⟫_ℂ) atTop (𝓝 (f a)) :=
    heat_block_limit _ j k _ _ (by simpa using (D).diagonal j j x)
      (by simpa using (D).diagonal k k y)
  refine ⟨⟨⟨f,?_⟩,?_⟩,fun _ => rfl⟩
  · intro a b
    refine tendsto_nhds_unique_of_eventuallyEq (limit (a+b)) ((limit a).add (limit b))
      (Eventually.of_forall fun n => ?_)
    have lhs := read (a+b) n
    have rhs := originalRNReadEq_add851 B C.R C.addClosed C.addLaw (read a n) (read b n)
    rw [add a b _ (originalU06Height_positive851 n)] at lhs
    obtain ⟨_,hl⟩ := lhs
    obtain ⟨_,hr⟩ := rhs
    have e := hl.symm.trans hr
    simp only [show originalWordHeatTime851 n = originalU06Height851 n from rfl,
      e,ContinuousLinearMap.add_apply,inner_add_right]
  · intro z a
    change f (z • a) = z * f a
    refine tendsto_nhds_unique_of_eventuallyEq (limit (z • a)) ((limit a).const_mul z)
      (Eventually.of_forall fun n => ?_)
    have lhs := read (z • a) n
    have rhs := originalRNReadEq_smul851 B C.R C.smulClosed C.smulLaw (read a n) z
    rw [smul a z _ (originalU06Height_positive851 n)] at lhs
    obtain ⟨_,hl⟩ := lhs
    obtain ⟨_,hr⟩ := rhs
    have e := hl.symm.trans hr
    simp only [show originalWordHeatTime851 n = originalU06Height851 n from rfl,
      e,ContinuousLinearMap.smul_apply,inner_smul_right]

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S₀ : NeutralShell E Y} {ξ : ℂ}
    {C₀ : CommonRead F S₀ ξ}
    {U : Type} [AddCommGroup U] [Module ℂ U] {J : OriginalU11RawFlux851 (V := U) S}
    {Z : ContinuumFields S.resolution (Bool × W)}
    {M₀ : Bool × W → OriginalU06HeatFamily851 S}
    {Q q : Fin 2 → Module.End ℂ W} {c : ℂ}
    {T : ThinAction F Q (originalFZLowerBar851 q c)} (R : PhysicalPair C₀ J Z M₀ q c T)

include R in
omit [FiniteDimensional ℂ E] in
theorem PhysicalPair.additive (p : Bool) (a b : W) (t : ℝ) (ht : 0 < t) :
    (M₀ (p,a+b)).matrix t = (M₀ (p,a)).matrix t + (M₀ (p,b)).matrix t := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  obtain ⟨l,hl⟩ := R.linear p (smoothed S ht x) (smoothed S ht y)
  rw [ContinuousLinearMap.add_apply,inner_add_right,flux_heat _ ht,flux_heat _ ht,flux_heat _ ht,
    heat_entry,heat_entry,heat_entry]
  change originalU06Read851 _ 0 _ _ = originalU06Read851 _ 0 _ _ + originalU06Read851 _ 0 _ _
  rw [originalU06PhysicalPointRead851 Z M₀ R.smear,originalU06PhysicalPointRead851 Z M₀ R.smear,
    originalU06PhysicalPointRead851 Z M₀ R.smear,hl,hl,hl,map_add]

#print axioms XuGap.NativeSchwartz.selected_linear
#print axioms XuGap.NativeSchwartz.PhysicalPair.additive
end XuGap.NativeSchwartz
