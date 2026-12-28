import D4Bridge.GeneratorPair
import D4Bridge.ProbePair

/-! For each pair of vacuum words it is enough that the ordinary Ward
value occur arbitrarily closely at arbitrarily large radii. The radii can
depend on the two words and on the tolerance. -/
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

def momentumAction (a : ι) (g : SpaceTest) (j : Fin 4) :=
  probeWord (Z.fields.smear a g).act (Z.fields.raisedP j)

def weakNormalization (κ : ℝ) : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport ⇑g → ∀ j (u v : List (Z.fields.fields univ)),
    ∀ ε : ℝ, 0 < ε → ∀ b : ℝ, ∃ r : ℝ, b ≤ r ∧
      dist (wordMatrix Z.fields (stressAction C κ a g j r) u v)
        (wordMatrix Z.fields (momentumAction (Z:=Z) a g j) u v) < ε

theorem probe_commutes {U : Type*} [Ring U] [Algebra ℂ U] (A X Y : U) :
    probeWord A X = probeWord A Y ↔ Commute (X - Y) A := by
  rw [← sub_eq_zero,← map_sub,probeWord_apply,smul_eq_zero,or_iff_right Complex.I_ne_zero,
    sub_eq_zero]
  rfl

theorem weak_ordinary (par : testParity C) (κ : ℝ) (hw : weakNormalization C κ) :
    ordinaryStress C κ := by
  intro a g hg
  let B := measuredProbe C par κ a g hg
  obtain ⟨P,hP⟩ := ordinary_profiles B hg
  obtain ⟨b,hb⟩ := eventually_atTop.1 hP
  have he (j) : P j = momentumAction (Z:=Z) a g j := by
    let d := max 1 b
    have hd : stressAction C κ a g j d = P j := (hb d (le_max_right _ _)).2 j
    obtain ⟨_,ha⟩ := action_pair C κ a g j (show 1 ≤ d from le_max_left _ _)
    rw [hd] at ha
    obtain ⟨_,hm⟩ := probe_pair (Z.fields.smear a g) (raised_pair Z.fields j)
    apply matrix_ext Z.fields Z.cyclic ha hm
    intro u v
    apply eq_of_dist_eq_zero
    by_contra h
    obtain ⟨r,hr,hr'⟩ := hw a g hg j u v _ (lt_of_le_of_ne dist_nonneg (Ne.symm h)) b
    have he' : stressAction C κ a g j r = P j := (hb r hr).2 j
    rw [he'] at hr'
    exact lt_irrefl _ hr'
  filter_upwards [hP] with r hr
  intro h φ hc hφ ht hm ho hz f hf j
  apply (probe_commutes _ _ _).mp
  exact (hr.1 h φ hc hφ ht hm ho hz f hf j).trans (he j)

#print axioms XuGap.NativeSchwartz.momentumAction
#print axioms XuGap.NativeSchwartz.weakNormalization
#print axioms XuGap.NativeSchwartz.probe_commutes
#print axioms XuGap.NativeSchwartz.weak_ordinary
end XuGap.NativeSchwartz
