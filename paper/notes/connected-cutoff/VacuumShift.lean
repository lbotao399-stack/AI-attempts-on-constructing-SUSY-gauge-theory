import VacuumRegion

/-! # One fixed probe works after translating the test cell back to zero -/
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1100000
local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ}

theorem origin_tile_time (i : Tile) : tileSite i 3 = 0 :=
  by
    change (Fin.snoc (tilePoint i) (0:ℝ) : Fin 4 → ℝ) (Fin.last 3) = 0
    rw [Fin.snoc_last]

namespace VacuumForm

theorem translated_cell (hB : VacuumForm B) {M : ℕ} (N : ℕ) (hN : M+5 ≤ N)
    {f : Test} (hf : tileReal f)
    (hs : ∀ x ∈ tsupport f, |x 3| ≤ M ∧ ∀ j : Fin 3, |x j.castSucc| ≤ 2) (i : Tile) :
    ∀ᶠ S in atTop, B (chargeShift (tileSite i) f) (chargeSequence S) = B f (chargeSequence N) := by
  let a := tileSite i
  have ha : a 3 = 0 := origin_tile_time i
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((M:ℝ)+5+‖a‖))] with S hS
  have hinv : chargeShift (-a) (chargeShift a f) = f := by
    ext x
    change f (x - -a - a) = f x
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have h := hB.move (-a) (chargeShift a f) (chargeSequence S)
  rw [hinv] at h
  refine h.symm.trans (hB.cell_probe (N:=2) hf
    (fun x => chargeSequence_isChargeSequence.real_profile S (x - -a))
    (chargeSequence_isChargeSequence.real_profile N) hs ?_)
  intro x hx
  change chargeSequence S (x - -a) = chargeSequence N x
  rw [sub_neg_eq_add]
  have h3 : (x+a) 3 = x 3 := by rw [PiLp.add_apply,ha,add_zero]
  rcases hx with ht | hx
  · have hz (R : ℕ) (v : Space) (hv : v 3 = x 3) : chargeSequence R v = 0 := by
      by_contra hn
      have h' := (chargeSequence_support R (subset_tsupport _ hn)).1
      rw [hv] at h'
      exact (show (2:ℝ) < |x 3| by exact_mod_cast ht).not_ge h'
    rw [hz S _ h3,hz N _ rfl]
  · have hM : (M:ℝ)+5 ≤ N := by exact_mod_cast hN
    have hK (j : Fin 3) : |x j.castSucc| < (M:ℝ)+5 := by
      have hj := hx j
      norm_num at hj
      linarith
    have hnx (j : Fin 3) : |x j.castSucc| ≤ (N:ℝ)+1 := by linarith [hK j]
    have hsx (j : Fin 3) : |(x+a) j.castSucc| ≤ (S:ℝ)+1 := by
      rw [PiLp.add_apply]
      exact (abs_add_le _ _).trans (by
        have h1 : |a j.castSucc| ≤ ‖a‖ := PiLp.norm_apply_le a _
        linarith only [hS,h1,hK j])

    rw [chargeSequence_plateau S _ hsx,chargeSequence_plateau N x hnx,h3]

end VacuumForm
end
end Paper
