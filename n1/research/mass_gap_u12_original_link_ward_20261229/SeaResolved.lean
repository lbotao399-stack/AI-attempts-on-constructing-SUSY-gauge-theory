import XuGap.SeaCharge
import XuGap.SeaMatch
import XuGap.SeaResolvent

/-!
# The two actual Majorana lines at every height

The centered line and the uncentered inverse separately obey the
constant-one bound. In the raw estimate there is no triangle loss
from the internal unit contact.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (u v : Slot n → ℂ)

def entry (G : Op n) (x : ℝ) := slice H G u (dualRow v) x

theorem entry_total (G : Op n) :
    ∑ x ∈ H.points, entry U H u v G x = (u ᵥ* (G * -charge)) ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec]
  exact slice_total H G u (dualRow v)

theorem ends_sum :
    ∑ x ∈ H.points, (len (u ᵥ* H.P x))^2 = (len u)^2 :=
  split_len _ _ _ H.total (fun x _ => by rw [H.adjoint,(H.fibre x).idempotent])

include ha

theorem charge_mask (G : Op n) (hc : ∀ x, H.P x * G = G * H.P x) (w : ℝ → ℝ → ℂ) :
    ∑ x ∈ H.points, ∑ y ∈ H.points, w x y * entry U H u (v ᵥ* H.P y) G x =
      ∑ x ∈ H.points, w x x * entry U H u v G x := by
  simp only [entry,← dual_project (fibre_charge U ha H _)]
  exact slice_mask H G _ _ hc w

include hm

theorem fibre_inverse (x : ℝ) :
    H.P x * (massive U m)⁻¹ = (massive U m)⁻¹ * H.P x := by
  rw [inverse_contact U ha hm,mul_add,add_mul,mul_one,one_mul,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,fibre_green U ha H hm]

theorem centred_cost (x : ℝ) (hx : x ∈ H.points) :
    height m x * ‖entry U H u v (green U m) x‖ ≤
      len (u ᵥ* H.P x) * len (v ᵥ* H.P x) := by
  have h := green_level U ha H hm hx
  rw [← Complex.ofReal_one,← Complex.ofReal_sub] at h
  have e := slice_estimate H (green U m) u (dualRow v) (fibre_green U ha H hm)
    (height_nonneg _ _) (sub_le_self 1 (H.range x hx).1) h
  rw [dual_project (fibre_charge U ha H x),dual_len] at e
  exact e

theorem raw_cost (x : ℝ) (hx : x ∈ H.points) :
    height m x * ‖entry U H u v (massive U m)⁻¹ x‖ ≤
      len (u ᵥ* H.P x) * len (v ᵥ* H.P x) := by
  have h := inverse_level (massive_unit β U m ha hm) (fibre_m U ha H x m)
    (positive_height U ha H hx m)
  rw [← Complex.ofReal_one] at h
  have e := slice_estimate H (massive U m)⁻¹ u (dualRow v) (fibre_inverse U ha H hm)
    (height_nonneg _ _) (le_refl 1) h
  rw [dual_project (fibre_charge U ha H x),dual_len] at e
  exact e

#print axioms XuGap.Measured.Sea.entry
#print axioms XuGap.Measured.Sea.entry_total
#print axioms XuGap.Measured.Sea.ends_sum
#print axioms XuGap.Measured.Sea.charge_mask
#print axioms XuGap.Measured.Sea.fibre_inverse
#print axioms XuGap.Measured.Sea.centred_cost
#print axioms XuGap.Measured.Sea.raw_cost

end XuGap.Measured.Sea
