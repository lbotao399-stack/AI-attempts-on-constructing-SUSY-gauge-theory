import ChargeLimit.IntrinsicEstimate
import ChargeLimit.IntrinsicStable

/-! Eliminate the unknown common phase before pooling. There are
three scalar regressions, for z/w, y/w and the squared modulus
of w. The identities hold even at unqualified indices. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}
variable {z w : ℂ} {a : Six} {r : ι → Six}

def Six.rhsZ (a : Six) := a.divT * a.weight
def Six.rhsY (a : Six) := -a.divS * a.weight

lemma System.regress_z (h : System a z y w) : a.rhsZ = a.det * (z / w) := by
  rw [Six.rhsZ,← mul_div_assoc,eq_div_iff h.nonzero,mul_comm a.det,h.cramer_z]
  ring

lemma System.regress_y (h : System a z y w) : a.rhsY = a.det * (y / w) := by
  rw [Six.rhsY,← mul_div_assoc,eq_div_iff h.nonzero,mul_comm a.det,h.cramer_y]
  ring

lemma System.regress_w (h : System a z y w) : a.energy = a.weight * (‖w‖:ℂ)^2 :=
  h.energy.trans (mul_comm _ _)

lemma Approximates.rhsZ (h : Approximates l r a) :
    Tendsto (fun i => (r i).rhsZ) l (𝓝 a.rhsZ) := h.divT.mul h.weight

lemma Approximates.rhsY (h : Approximates l r a) :
    Tendsto (fun i => (r i).rhsY) l (𝓝 a.rhsY) := h.divS.neg.mul h.weight

lemma normalize_mul (hw : w ≠ 0) (z : ℂ) :
    (‖w‖:ℂ) * (z / w) = Ordered.phase w * z := by
  rw [← phase_mul hw]
  field_simp

end ChargeLimit.Intrinsic
