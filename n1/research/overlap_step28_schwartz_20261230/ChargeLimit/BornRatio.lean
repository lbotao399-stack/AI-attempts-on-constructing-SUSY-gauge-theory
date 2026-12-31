import ChargeLimit.BornUV
import ChargeLimit.WardFirst
import ChargeLimit.WardAll

/-! Which current could be conserved? Once the reference is nonzero,
a single pair fixes the candidate for every test, modulo overall scale.
No implication from one cancellation to conservation is used. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open GNS

def ratio (D : Data) (q : 𝓢(Points 2,ℂ)) :=
  -measurement D 1 0 q / measurement D 0 1 q

theorem Witness.cancellation (h : Witness D q) (z y : ℂ) :
    measurement D z y q = 0 ↔ y = z * ratio D q := by
  rw [linear D z y,ratio,← mul_div_assoc,eq_div_iff h.2,mul_neg]
  constructor
  · exact fun he => by linear_combination he
  exact fun he => by linear_combination he

theorem Witness.forced (h : Witness D q) (hp : TwoPoint D z y) :
    y = z * ratio D q := (h.cancellation z y).mp (hp 0 (.inl rfl) spectator _ h.1)

theorem Witness.determinant (h : Witness D q) (hp : TwoPoint D z y)
    (hu : TwoPoint D u v) : z * v = u * y := by
  rw [h.forced hp,h.forced hu]
  ring

theorem Witness.independent (h : Witness D q) {q' : 𝓢(Points 2,ℂ)}
    (h' : Witness D q') (hp : TwoPoint D z y) (hz : z ≠ 0) :
    ratio D q = ratio D q' :=
  mul_left_cancel₀ hz ((h.forced hp).symm.trans (h'.forced hp))

theorem quiet_iff_pair (h : BoundedLimit L) (B : TestFamily) (z y : ℂ) :
    Quiet B L z y ↔ TwoPoint L.table z y := by
  obtain ⟨S,_,P,R,ht,hw,hm⟩ := aggregate_law h
  rw [quiet_iff B h,← promote B h,vacuum_ae B hw hm,averaged_iff ht hw]

theorem Witness.rigid (h : Witness L.table q) (hb : BoundedLimit L)
    {B : TestFamily} (hc : Quiet B L z y) :
    y = z * ratio L.table q := h.forced ((quiet_iff_pair hb B z y).mp hc)

end ChargeLimit.Born
