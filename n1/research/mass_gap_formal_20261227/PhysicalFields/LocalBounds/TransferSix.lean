import LocalBounds.PhysicalPair
import LocalBounds.SharedDisplacement

/-!
# The six products use one energy and one common transfer

Raw entries are indexed by the physical radius and the physical cutoff.
After a relative dilation the second argument is the scaled energy u.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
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

variable {z : Z} {q : Charges g φ}

def Compose.testSix (m : Motion s) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) : Products (Op H) where
  bs r u := operatorTest m (u/r) (d (u/r)) (P.bs r (u/r))
  sb r u := operatorTest m (u/r) (d (u/r)) (P.sb r (u/r))
  ea r u := operatorTest m (u/r) (d (u/r)) (P.ea r (u/r))
  ae r u := operatorTest m (u/r) (d (u/r)) (P.ae r (u/r))
  asig r u := operatorTest m (u/r) (d (u/r)) (P.asig r (u/r))
  siga r u := operatorTest m (u/r) (d (u/r)) (P.siga r (u/r))

theorem Compose.test_six_motion (m : Motion s) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) {r : ℝ} (hr : 0 < r) (e : ℝ) :
    (testSix m d P).m r (r*e) = operatorTest m e (d e) (P.m r e) := by
  change (postProducts (operatorTest m (r*e/r) (d (r*e/r))) P).m r (r*e/r) = _
  rw [post_motion,mul_div_cancel_left₀ _ hr.ne']

theorem Compose.test_six_far (m : Motion s) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) (e : ℝ) :
    (testSix m d P).asig e⁻¹ 1 + (testSix m d P).siga e⁻¹ 1 =
      operatorTest m e (d e) (P.asig e⁻¹ e + P.siga e⁻¹ e) := by
  simp only [testSix,one_div,inv_inv,map_add]

def Compose.waveTerms (q : Charges g φ) (z : Z) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) (X Y : ℝ → Op H) (e : ℝ) :
    Displace.Terms (Op H) (Op H) where
  B := operatorTest m e (d e)
  p := if he : 0 < e then waveP g he.le (d e) z else 0
  q := if he : 0 < e then waveQ q he.le (d e) z else 0
  Z := X e
  Y := Y e
  M t := P.m (Real.exp t) e
  W := operatorTest m e (d e) (P.asig e⁻¹ e + P.siga e⁻¹ e)

theorem Compose.wave_reads (q : Charges g φ) (z : Z) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) (X Y : ℝ → Op H) (e : ℝ) :
    (testSix m d P).Reads (waveTerms q z d P X Y e) e :=
  ⟨fun t _ => (test_six_motion m d P (Real.exp_pos t) e).symm,(test_six_far m d P e).symm⟩

theorem Compose.wave_actions (q : Charges g φ) (z : Z) (d : ℝ → CompactTransfer)
    (P : Products (Op H)) (X Y : ℝ → Op H) (he : 0 < e) :
    let F := waveTerms q z d P X Y e
    (∀ A, F.q A = dotted q he.le (dottedWeights z) (F.B A)) ∧
    (∀ A, F.p A = partialSum g he.le (rayWeights z) (F.B A)) ∧
      ∀ A, F.p A = (operatorOrbit m).read e (diff (d e) (bar z) z) A := by
  simp only [waveTerms,dif_pos he]
  exact ⟨fun _ => rfl,fun _ => rfl,tested_partial g he z (d e)⟩

#print axioms XuGap.Compose.test_six_motion
#print axioms XuGap.Compose.test_six_far
#print axioms XuGap.Compose.wave_reads
#print axioms XuGap.Compose.wave_actions
end XuGap
