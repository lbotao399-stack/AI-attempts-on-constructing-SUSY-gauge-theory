import CommonRing.TotalEntries
import XuGap.ActualStressNormalizationFromOriginal
import XuGap.ChartLocalTest

/-! A single time profile. The radius witnessing each tolerance may depend
on both exterior words, the local probe and the component. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)
    (T : HookIdx → HookIdx → ι)
local notation "D" => J.resolution.smooth

def wordStress (w : ℕ → D) : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) →
    ∀ j i k (ε R : ℝ), 0 < ε → ∃ t : ℝ, R ≤ t ∧
      ‖⟪w i,probeWord (Z.fields.smear a g).act
        (Z.fields.hookOperator (T j 0) (fixedProfile t) - Z.fields.raisedP j) (w k)⟫_ℂ‖ < ε

def conservedStress : Prop :=
  ∀ j (f : HookFn), HasCompactSupport f.val →
    ∑ k, Z.fields.hookOperator (T j k) (hookD k f) = 0

theorem even_hook_local (i : ι) (hi : Z.fields.parity i = false) :
    Z.fields.densityLocal (Z.fields.hookOperator i) := by
  intro a g hg f hf he
  rw [Z.fields.hook_compact i f hf]
  have h := Z.fields.localPair i a _ g (realSpaceTest_compact f hf) hg
    (fun x hx => he x (realSpaceTest_support hf hx))
  simp only [hi,Bool.false_and,Bool.false_eq_true,if_false] at h
  exact h

variable (even : ∀ i j, Z.fields.parity (T i j) = false) (div : conservedStress Z T)

def probedStress (even : ∀ i j, Z.fields.parity (T i j) = false) (div : conservedStress Z T)
    (a : ι) (g : SpaceTest) (hg : HasCompactSupport (⇑g : Momentum → ℂ)) :
    RaisedStress (Module.End ℂ (D)) (tsupport g) where
  T j k := (probeWord (Z.fields.smear a g).act).comp (Z.fields.hookOperator (T j k))
  conserve j f hf := by
    simp only [LinearMap.comp_apply,← map_sum,div j f hf,map_zero]
  locality j k := (even_hook_local Z _ (even j k)).probe a g hg

variable (w : ℕ → J.resolution.smooth) (dense : Dense (↑(Submodule.span ℂ (range fun i => (w i : H))) : Set H))
    (test : wordStress Z T w)

include dense test in
theorem fixed_word_charge (a : ι) (g : SpaceTest) (hg : HasCompactSupport (⇑g : Momentum → ℂ))
    {b r : ℝ} (hb : tsupport g ⊆ localCone b) (hr : 1 ≤ r) (hbr : b < r) (j : HookIdx) :
    (probedStress Z T even div a g hg).T j 0 (fixedProfile r) =
    probeWord (Z.fields.smear a g).act (Z.fields.raisedP j) := by
  let B := probedStress Z T even div a g hg
  have adj : ∃ X, CoreAdjoint (B.T j 0 (fixedProfile r)) X := by
    change ∃ X, CoreAdjoint (probeWord (Z.fields.smear a g).act
      (Z.fields.hookOperator (T j 0) (fixedProfile r))) X
    rw [Z.fields.hook_compact _ _ (fixedProfile_compact hr)]
    exact (show CoreAdjoint _ _ from (Z.fields.smear a g).formal).probe
      (show CoreAdjoint _ _ from (Z.fields.smear _ _).formal)
  obtain ⟨_,ha⟩ := adj
  obtain ⟨_,hp⟩ := (show CoreAdjoint _ _ from (Z.fields.smear a g).formal).probe (Z.raised_adjoint j)
  apply total_operator_ext w dense ha hp
  intro i k
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨t,ht,he⟩ := test a g hg j i k _ r (norm_pos_iff.mpr hn)
  rw [map_sub,LinearMap.sub_apply,inner_sub_right] at he
  exact (lt_irrefl _ (by
    conv at he => rhs; rw [B.wall_constant hr hbr hb ht j]
    exact he))

#print axioms XuGap.NativeSchwartz.wordStress
#print axioms XuGap.NativeSchwartz.conservedStress
#print axioms XuGap.NativeSchwartz.even_hook_local
#print axioms XuGap.NativeSchwartz.probedStress
#print axioms XuGap.NativeSchwartz.fixed_word_charge
end XuGap.NativeSchwartz
