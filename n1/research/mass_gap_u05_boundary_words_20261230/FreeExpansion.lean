import BoundaryWords.RelativeMonomial

/-! Expansion and exact norm of a raw monomial, in the same free algebra as the original ordered comparison. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}

theorem mon_coefficient (l : List (Slot n)) : coeffs (mon l) =
    Finsupp.single (FreeMonoid.ofList l) 1 := by
  unfold coeffs
  induction l with
  | nil => rw [show mon ([] : List (Slot n)) = 1 from rfl,map_one]; rfl
  | cons i l ih =>
    rw [show mon (i::l) = FreeAlgebra.ι ℂ i * mon l by simp [mon],map_mul,ih]
    have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n)) (FreeAlgebra.ι ℂ i) =
        MonoidAlgebra.single (FreeMonoid.of i) (1:ℂ) := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
    rw [e]
    erw [MonoidAlgebra.single_mul_single]
    rw [one_mul]
    rfl

theorem coeff_expansion (P : Obs n) :
    P = ∑ l ∈ (coeffs P).support, coeffs P l • mon l.toList := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n)).injective
  rw [map_sum]
  change coeffs P = ∑ l ∈ (coeffs P).support, coeffs (coeffs P l • mon l.toList)
  simp only [coeffs_scale,mon_coefficient,FreeMonoid.ofList_toList,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single (coeffs P)).symm

theorem weighted_mon (m : ℝ) (l : List (Slot n)) :
    weighted m (mon l) = ((Real.sqrt m)⁻¹)^l.length := by
  simp [weighted,mon_coefficient,Finsupp.support_single_ne_zero]

#print axioms BoundaryWords.mon_coefficient
#print axioms BoundaryWords.coeff_expansion
#print axioms BoundaryWords.weighted_mon

end BoundaryWords
end
