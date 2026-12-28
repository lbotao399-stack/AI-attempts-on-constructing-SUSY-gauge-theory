import DescentBands
import XuGap.FilterActions

/-!
# The charge on both orders of the Euclidean first descendant

In the middle block the two summands have opposite inner-boundary
terms. At each external end the generator on the large energy band
restricts to the generator on the small one.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H} {d e : ℝ}

theorem variation_ends {q Q L R : H →L[ℂ] H} (h : q * L = L * Q) (k : R * q = Q * R)
    (X : H →L[ℂ] H) :
    bandAct q true (L * X * R) = L * bandAct Q true X * R := by
  change descentPhase • (q * (L * X * R) + L * X * R * q) =
    L * (descentPhase • (Q * X + X * Q)) * R
  rw [← mul_assoc q,← mul_assoc q,h,mul_assoc _ R q,k]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_assoc]

theorem derivative_ends {p P L R : H →L[ℂ] H} (h : p * L = L * P) (k : R * p = P * R)
    (X : H →L[ℂ] H) :
    bandTranslate p (L * X * R) = L * bandTranslate P X * R := by
  change Complex.I • (p * (L * X * R) - L * X * R * p) =
    L * (Complex.I • (P * X - X * P)) * R
  rw [← mul_assoc p,← mul_assoc p,h,mul_assoc _ R p,k]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_assoc]

theorem middle_descent {Q P A S U : H →L[ℂ] H}
    (h : bandAct Q true A = bandTranslate P S)
    (s : Commute Q S) (u : Commute Q U) (t : Commute P U) :
    bandAct Q true (A * U * S + S * U * A) = bandTranslate P (S * U * S) := by
  have a : bandAct Q true (A * U * S) = bandAct Q true A * U * S := by
    have g := variation_ends (Q := Q) (q := Q) (L := 1) (R := U * S)
      (by simp) (u.mul_right s).symm.eq A
    simpa only [one_mul,mul_assoc] using g
  have b : bandAct Q true (S * U * A) = S * U * bandAct Q true A := by
    have g := variation_ends (Q := Q) (q := Q) (L := S * U) (R := 1)
      (s.mul_right u).eq (by simp) A
    simpa only [mul_one] using g
  rw [map_add,a,b,h]
  change (Complex.I • (P * S - S * P)) * U * S +
    S * U * (Complex.I • (P * S - S * P)) = Complex.I • (P * (S * U * S) - S * U * S * P)
  have r : P * (U * S) = U * (P * S) := by rw [← mul_assoc,t.eq,mul_assoc]
  simp only [mul_smul_comm,smul_mul_assoc,sub_mul,mul_sub,mul_assoc,r]
  module

def end_left (J : JointSpectrum H) (x : FourMomentum) (d : ℝ) :=
  J.read (external_wave x d) * J.cut d

def end_right (J : JointSpectrum H) (x : FourMomentum) (d : ℝ) :=
  J.cut d * J.read (external_wave x d)

theorem BandGenerator.ends {Q : ℝ → H →L[ℂ] H}
    (a : BandGenerator J Q) (hd : 0 ≤ d) (h : d ≤ e) (x : FourMomentum) :
    Q d * end_left J x d = end_left J x d * Q e ∧
    end_right J x d * Q d = Q e * end_right J x d := by
  have u := (a.borel hd (external_bounded x d)).eq
  unfold end_left end_right
  constructor
  · rw [← mul_assoc,u,mul_assoc,a.right hd le_rfl,mul_assoc,a.left hd h]
  rw [mul_assoc,← u,← mul_assoc,a.left hd le_rfl,← mul_assoc,a.right hd h]

#print axioms XuGap.EnergyUnits.variation_ends
#print axioms XuGap.EnergyUnits.derivative_ends
#print axioms XuGap.EnergyUnits.middle_descent
#print axioms XuGap.EnergyUnits.BandGenerator.ends
end EnergyUnits
end XuGap
