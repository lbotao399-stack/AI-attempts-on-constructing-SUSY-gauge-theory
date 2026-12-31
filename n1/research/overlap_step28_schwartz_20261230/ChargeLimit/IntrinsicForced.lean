import ChargeLimit.IntrinsicSlope
import ChargeLimit.IntrinsicActive

/-! The spin and spectator need not be selected in advance.
Every admissible denominator gives the same projective coordinate. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}

theorem Active.forced (ha : Active B D) (hc : TwoPoint D z y) : y = z * slope B D := by
  unfold Active at ha
  unfold slope quotient
  rw [dif_pos ha]
  exact Slot.forced _ ha.choose_spec hc

theorem Active.leading (ha : Active B D) (hc : TwoPoint D z y)
    (hn : z = 0 → y = 0 → False) : z ≠ 0 :=
  fun hz => hn hz (by rw [ha.forced hc,hz,zero_mul])

theorem Active.independent (ha : Active B D) (hc : TwoPoint D z y) (hz : z ≠ 0)
    {C : TestFamily} (p : Slot C) (hp : p.read D 0 1 ≠ 0) : p.slope D = slope B D :=
  mul_left_cancel₀ hz ((p.forced hp hc).symm.trans (ha.forced hc))

theorem Active.projective (ha : Active B D) (hc : TwoPoint D z y) (hz : z ≠ 0)
    (hg : TwoPoint D u v) : v = (u / z) * y := by
  rw [ha.forced hg,ha.forced hc,← mul_assoc,div_mul_cancel₀ _ hz]

theorem Active.born (ha : Active B D) (hc : TwoPoint D z y) (hz : z ≠ 0)
    {q : 𝓢(Points 2,ℂ)} (hq : Witness D q) : ratio D q = slope B D :=
  mul_left_cancel₀ hz ((hq.forced hc).symm.trans (ha.forced hc))

end ChargeLimit.Intrinsic
