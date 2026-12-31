import ChargeLimit.Radii

/-! Tiling the equal-time plane. The action on *any* compact letter is
a finite sum of translates of one fixed compact smearing. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Cells Grid Paired
variable {T : QuantumTheory} {F : Test → Op T}

lemma OddForm.patch_zero (h : OddForm T F) (V : Kinematics T)
    (hz : F (tile standard) = 0) (N : ℕ) : F (patch standard N 0) = 0 := by
  have he (a : Spatial) : F (tr a (tile standard)) = 0 := by
    apply LinearMap.ext
    intro v
    have hh := h.translate V a (tile standard) (move V (-a) v)
    rw [hz,LinearMap.zero_apply,map_zero] at hh
    have hi : move V a (move V (-a) v) = v := by simpa using move_inv V (-a) v
    rw [hi] at hh
    exact hh.symm
  unfold patch
  induction box N using Finset.induction_on with
  | empty => rw [Finset.sum_empty,h.at_zero V]
  | @insert i s hi ih => rw [Finset.sum_insert hi,h.add_test V,he,ih,add_zero]

lemma patch_shell (m : ℕ) :
    Outside (length m) 2 (patch standard (m+2) 0 - standard m) := by
  apply outside_of_bounds
  · intro x hx
    have hi : ‖space x‖ ≤ ((m+2:ℕ):ℝ)-1 := by push_cast; unfold length at hx; linarith
    rw [sub_apply,patch_eq,add_zero,θ_sum _ _ hi,mul_one,standard_time,standard_flat _ hx.le,sub_self]
  · intro x hx
    simp [patch_eq,standard_eq,standard_time,τ_zero hx]

theorem tile_action (V : Kinematics T) (J : Current T) (n : ℕ) (l : Paper.Field)
    {f : Test} (hf : f ∈ supported n) :
    δ (J.S 3 (patch standard (innerIndex n+2) 0)) (T.field l f) (sign (parity l)) =
      δ (J.J standard (innerIndex n)) (T.field l f) (sign (parity l)) := by
  have he := (J.odd 3).shell_swap V l (patch_shell (innerIndex n)) (supported.within hf)
    (by simp [length,innerIndex]; linarith)
  rw [(J.odd 3).sub V] at he
  exact LinearMap.ext he.of_sub

theorem tile_silent (V : Kinematics T) (J : Current T) (h : J.S 3 (tile standard) = 0)
    (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ i in atTop, δ (J.J standard i) (T.field l f) (sign (parity l)) = 0 := by
  obtain ⟨n,hf⟩ := supported.exists hf
  filter_upwards [field_at V J l hf] with i hi
  rw [← hi,← tile_action V J n l hf,(J.odd 3).patch_zero V h]
  simp [δ]

end ChargeLimit.Physical
