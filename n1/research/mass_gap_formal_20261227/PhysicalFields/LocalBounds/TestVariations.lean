import LocalBounds.PointVariation
import LocalBounds.SiteFrame

/-!
The tested variation identities use the same Fourier profile, the same
ray, and both cut charges of the original translation representation.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z}

theorem Compose.ray_motion (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (x : Spacetime) :
    let S := rayAlgebra q.physical hz
    (Commute ((m.tr e).L x) (S.cutQ q.cut he.le 0) ∧
      Commute ((m.tr e).R x) (S.cutQ q.cut he.le 0)) ∧
    (Commute ((m.tr e).L x) (S.cutBar q.cut he.le 0) ∧
      Commute ((m.tr e).R x) (S.cutBar q.cut he.le 0)) := by
  have l := ray_cut_comm q.physical hz q.cut he.le ((m.tr e).L x) fun i =>
    ⟨(charge_motion q he i x).1,(bar_motion q he i x).1⟩
  have r := ray_cut_comm q.physical hz q.cut he.le ((m.tr e).R x) fun i =>
    ⟨(charge_motion q he i x).2,(bar_motion q he i x).2⟩
  exact ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩

theorem Compose.test_variations (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (f : CompactTransfer) {A B C : Op H}
    (h : let S := rayAlgebra q.physical hz
         B = S.cutQ q.cut he.le 0 * A - A * S.cutQ q.cut he.le 0 ∧
         C = S.cutBar q.cut he.le 0 * A - A * S.cutBar q.cut he.le 0) :
    let S := rayAlgebra q.physical hz
    let V := operatorTest m e f A
    operatorTest m e f B = S.cutQ q.cut he.le 0 * V - V * S.cutQ q.cut he.le 0 ∧
    operatorTest m e f C = S.cutBar q.cut he.le 0 * V - V * S.cutBar q.cut he.le 0 := by
  rw [h.1,h.2]
  exact ⟨tested_bracket m e f _ (fun x => (ray_motion q hz he x).1) A,
    tested_bracket m e f _ (fun x => (ray_motion q hz he x).2) A⟩

theorem Compose.test_point_variations (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (f : CompactTransfer) {A B C : Point s}
    (hb : formVariation A B (undottedCharge q.physical z) (spinCharge q.physical z))
    (hc : formVariation A C (spinCharge q.physical z) (undottedCharge q.physical z)) :
    let S := rayAlgebra q.physical hz
    let V := operatorTest m e f (A.block e)
    operatorTest m e f (B.block e) = S.cutQ q.cut he.le 0 * V - V * S.cutQ q.cut he.le 0 ∧
    operatorTest m e f (C.block e) = S.cutBar q.cut he.le 0 * V - V * S.cutBar q.cut he.le 0 :=
  test_variations q hz he f
    (point_brackets (rayAlgebra q.physical hz) q.cut he hb hc)

#print axioms XuGap.Compose.ray_motion
#print axioms XuGap.Compose.test_variations
#print axioms XuGap.Compose.test_point_variations
end XuGap
