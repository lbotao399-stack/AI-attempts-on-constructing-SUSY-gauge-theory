-- SPDX-License-Identifier: Apache-2.0
import OctoberShootingOrder

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open Finset

/-- In one October campaign compare any two successful shooting histories at
    the same cutoff and volume. The common one-loop entries cancel, and the
    difference from their coarse separation has a uniform physical price. -/
theorem tuned_coupling_separation {G : Gauge} {R : Run G} (T : Campaign R)
    {N p : ℕ} (P Q : Muse.Contest N p T.L) (j : Fin (N+1)) :
    let a := R.alloy.B.a
    let δ := (Q.trail 0).beta - (P.trail 0).beta
    |((Q.trail j).beta - (P.trail j).beta) - δ| ≤
      (Muse.brace a j / (16 * Muse.brace a 0)) * |δ| := by
  intro a δ
  let O := T.halls p N
  let u := Muse.Contest.weightA T.gains O P Q
  have nonneg : 0 ≤ u := norm_nonneg _
  have weight : u ≤ 2 * |δ| / Muse.brace a 0 := Muse.Contest.track T.gains O P Q
  have rise := Muse.Contest.strideB P Q j
  change (Q.trail j).beta - (P.trail j).beta = δ - _ at rise
  rw [rise,sub_sub_cancel_left,abs_neg]
  have budget := (Muse.Contest.vault T.gains O P).accounts j
  calc
    _ ≤ ∑ k ∈ FullVolume.Amp.prior N j, ‖Q.owed k - P.owed k‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ FullVolume.Amp.prior N j, Muse.stow a T.pay k * (4*u) := by
      apply sum_le_sum
      intro k _
      exact (Muse.Contest.beauty T.gains O P Q k).2.trans_eq (by dsimp only [u,a]; ring)
    _ = (∑ k ∈ FullVolume.Amp.prior N j, Muse.stow a T.pay k) * (4*u) := (sum_mul ..).symm
    _ ≤ (FullVolume.Amp.glint * Muse.brace a j) * (4*u) :=
      mul_le_mul_of_nonneg_right budget (by positivity)
    _ ≤ (FullVolume.Amp.glint * Muse.brace a j) * (4*(2*|δ|/Muse.brace a 0)) := by
      have pos := Muse.Contest.braceP T.gains j
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num [FullVolume.Amp.glint]) pos.le)
      linarith
    _ = _ := by unfold FullVolume.Amp.glint; ring

end OctoberRecovery
#print axioms OctoberRecovery.tuned_coupling_separation
