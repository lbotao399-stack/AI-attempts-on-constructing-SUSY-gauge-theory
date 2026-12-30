import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Periodicity and the infinitesimal turn law suffice for the
ground-state assertion in Sectors §2. The argument uses only first
derivatives. No spectral representation for a boost is required. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ v : ℝ → H}

theorem turn_midpoint (hd : ∀ t, HasDerivAt γ (v t) t)
    (hs : ∀ x y, ⟪v x,γ y⟫_ℂ = ⟪γ x,v y⟫_ℂ) (a t : ℝ) :
    ⟪γ (a + t),γ (a - t)⟫_ℂ = ⟪γ a,γ a⟫_ℂ := by
  let f := fun s : ℝ => ⟪γ (a + s),γ (a - s)⟫_ℂ
  have h (s : ℝ) : HasDerivAt f 0 s := by
    have h₁ := (hd (a+s)).comp_const_add a s
    have h₂ := (hd (a-s)).comp_const_sub a s
    have he := h₁.inner ℂ h₂
    rw [inner_neg_right,hs,neg_add_cancel] at he
    exact he
  simpa only [f,add_zero,sub_zero] using
    is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem turn_constant (hd : ∀ t, HasDerivAt γ (v t) t)
    (hs : ∀ x y, ⟪v x,γ y⟫_ℂ = ⟪γ x,v y⟫_ℂ)
    {p : ℝ} (hp : p ≠ 0) (hγ : Function.Periodic γ p) (x y : ℝ) : γ x = γ y := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := (hγ.compact_of_continuous hp hc).exists_isMaxOn
    (range_nonempty γ) continuous_norm.continuousOn
  have h (t : ℝ) : ‖γ t‖^2 ≤ ‖γ a‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ha (mem_range_self t)) 2
  have eq (t : ℝ) : γ (a+t) = γ (a-t) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [@norm_sub_sq ℂ _ _ _ _,turn_midpoint hd hs,inner_self_eq_norm_sq]
    linarith [h (a+t),h (a-t)]
  have hn (t : ℝ) : ‖γ t‖^2 = ‖γ a‖^2 := by
    have hh := turn_midpoint hd hs a (t-a)
    rw [←eq,add_sub_cancel] at hh
    simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hh
  have hm := turn_midpoint hd hs ((x+y)/2) ((x-y)/2)
  rw [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at hm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [@norm_sub_sq ℂ _ _ _ _,hm,inner_self_eq_norm_sq,hn x,hn y,hn ((x+y)/2)]
  ring

#print axioms XuGap.SelectedSector.turn_midpoint
#print axioms XuGap.SelectedSector.turn_constant
end XuGap.SelectedSector
