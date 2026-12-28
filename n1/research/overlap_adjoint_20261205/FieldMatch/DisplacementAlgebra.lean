import OrderedDescent

/-!
# The graded two-site displacement before removing the middle cut

The left and right sites move in opposite directions about the midpoint.
The two odd products have the same sign after restoring time order.
Neither field is commuted through the middle multiplier.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem even_ends {q Q L R : H →L[ℂ] H} (h : q * L = L * Q) (k : R * q = Q * R)
    (X : H →L[ℂ] H) :
    bandAct q false (L * X * R) = L * bandAct Q false X * R := by
  change descentPhase • (q * (L * X * R) - L * X * R * q) =
    L * (descentPhase • (Q * X - X * Q)) * R
  rw [← mul_assoc q,← mul_assoc q,h,mul_assoc _ R q,k]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_assoc]

theorem odd_product {Q U : H →L[ℂ] H} (u : Commute Q U) (A B : H →L[ℂ] H) :
    bandAct Q false (A * U * B) =
      bandAct Q true A * U * B - A * U * bandAct Q true B := by
  change descentPhase • (Q * (A * U * B) - A * U * B * Q) =
    (descentPhase • (Q * A + A * Q)) * U * B - A * U * (descentPhase • (Q * B + B * Q))
  have r : Q * (U * B) = U * (Q * B) := by rw [← mul_assoc,u.eq,mul_assoc]
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_assoc,r]
  module

theorem displaced_product {P U : H →L[ℂ] H} (h : Commute P U) (A B : H →L[ℂ] H) :
    bandTranslate P (A * U * B) =
      bandTranslate P A * U * B + A * U * bandTranslate P B := by
  change Complex.I • (P * (A * U * B) - A * U * B * P) =
    (Complex.I • (P * A - A * P)) * U * B + A * U * (Complex.I • (P * B - B * P))
  have r : P * (U * B) = U * (P * B) := by rw [← mul_assoc,h.eq,mul_assoc]
  simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_assoc,r]
  module

theorem displaced_middle {Q P D U S A T B : H →L[ℂ] H}
    (u : Commute Q U) (s : Commute Q S) (p : Commute P U)
    (first : bandAct Q true A = bandTranslate P S)
    (tangent : bandAct Q true T = bandTranslate D S)
    (curl : bandTranslate D A - bandTranslate P T = bandAct Q false B) :
    bandTranslate D A * U * S - S * U * bandTranslate D A +
      bandTranslate D S * U * A - A * U * bandTranslate D S =
    bandTranslate P (T * U * S - S * U * T) +
      bandAct Q false (B * U * S - S * U * B + (T * U * A + A * U * T)) := by
  have l : bandAct Q false (B * U * S) = bandAct Q false B * U * S := by
    simpa only [one_mul,mul_assoc] using
      (even_ends (Q := Q) (q := Q) (L := 1) (R := U*S)
        (by simp) (u.mul_right s).symm.eq B)
  have r : bandAct Q false (S * U * B) = S * U * bandAct Q false B := by
    simpa only [mul_one] using
      (even_ends (Q := Q) (q := Q) (L := S*U) (R := 1)
        (s.mul_right u).eq (by simp) B)
  rw [map_sub,displaced_product p,displaced_product p,map_add,map_sub,l,r,
      map_add,odd_product u,odd_product u,first,tangent,← curl]
  simp only [sub_mul,mul_sub]
  abel

#print axioms XuGap.EnergyUnits.even_ends
#print axioms XuGap.EnergyUnits.odd_product
#print axioms XuGap.EnergyUnits.displaced_product
#print axioms XuGap.EnergyUnits.displaced_middle
end EnergyUnits
end XuGap
