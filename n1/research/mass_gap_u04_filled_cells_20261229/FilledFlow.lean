import XuGap.FilledPromote
import XuGap.FilledSmall

/-!
# The local-to-global recursion on the actual labelled families

The improved bound for mixed terms is at the fixed radius.
The weak bound at the moving radius is derived when it is needed.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ : Type} [DecidableEq Λ] {S : Scale} {O : Onset S} {Y : ℕ → Sheet Λ}
    {N l : ℕ} {G C ρ : ℝ} (h : Inputs S O Y N G C)

include h

theorem Inputs.single (hρ : 0 < ρ) (hr : ρ ≤ 1) (hl : l ≤ N) :
    (Y l).bound (Y l).localSet (O.radius ρ l) (G*C*shell * ρ * exp (-S.a l)) := by
  intro z s hs
  exact (h.one l hl z s hs).local_sum (O.radius_pos hρ l).le hρ.le hr (S.apos l)
    (O.radius_le hρ.le l) h.hG h.hC

theorem Inputs.mixed (hρ : 0 < ρ) (hr : ρ ≤ 1)
    (hs : ∀ j, S.P j * (2 * (G*C*shell * ρ * O.cap (j+1))) ≤ 1/2) (hl : l ≤ N) :
    (Y l).bound (Y l).crossSet (O.radius ρ 0) (G*C*shell * ρ * O.mixed l) := by
  have hb : 0 ≤ G*C*shell * ρ :=
    mul_nonneg (mul_nonneg (mul_nonneg h.hG h.hC) shell_pos.le) hρ.le
  induction hl using Nat.decreasingInduction with
  | self =>
    intro z s hsub
    have he : s = ∅ := by
      rw [h.bare] at hsub
      exact Finset.eq_empty_iff_forall_not_mem.mpr (fun _ hmem => hsub hmem)
    rw [he, Finset.sum_empty]
    exact mul_nonneg hb (O.mixed_pos _).le
  | of_succ j hj ih =>
    let B := G*C*shell * ρ * O.cap (j+1)
    have hB : 0 ≤ B := mul_nonneg hb (O.cap_pos _).le
    have nn := O.radius_pos hρ (j+1)
    have hr' : O.radius ρ (j+1) ≤ 1 :=
      (O.radius_le hρ.le _).trans (mul_le_one₀ hr (exp_pos _).le
        (exp_le_one_iff.mpr <| neg_nonpos.mpr (S.Hpos _)))
    have hx := (Y (j+1)).weaken (h.single hρ hr hj) nn.le le_rfl
      (mul_le_mul_of_nonneg_left (O.local_le (j+1)) hb)
    have hy := (Y (j+1)).weaken ih nn.le (O.radius_zero hρ.le _)
      (mul_le_mul_of_nonneg_left (O.mix_le (j+1)) hb)
    have small : S.P j * (B+B) ≤ 1/2 := by rw [← two_mul]; exact hs j
    intro z s hsub
    obtain ⟨t, ht⟩ := h.hits j hj _ nn hr' B B hB hB small hx hy z s hsub
    refine O.promote (Y j) z s hsub hb hρ (h.apart j hj) (ht.trans ?_)
    exact raw_sum t (S.hP j) (S.hT j) hB hB le_rfl le_rfl (hs j)

#print axioms XuGap.Filled.Inputs.single
#print axioms XuGap.Filled.Inputs.mixed

end XuGap.Filled
