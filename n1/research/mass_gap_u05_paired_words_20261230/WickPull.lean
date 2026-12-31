import PairedWords.Normal

/-! Pull a centered creator across the word. Only the complementary part can contract. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

theorem through_surplus (h : Filled F occupation) (a i : Slot n) :
    col F false a * surplus F i = contact a i • (1:A) - surplus F i * col F false a := by
  rw [eq_sub_iff_add_eq,← ac,surplus]
  have e := ac_contact F h a i
  have t := ac_col F h false a i
  unfold ac at *
  rw [mul_sub,sub_mul,← e]
  linear_combination (norm := abel) -t

theorem pass_col (h : Filled F occupation) (a i : Slot n) :
    col F false a * col F false i = -(col F false i * col F false a) :=
  eq_neg_of_add_eq_zero_left (ac_col F h false a i)

theorem through_wick (h : Filled F occupation) (a : Slot n) (l : List (Slot n)) :
    col F false a * wick F l = contractions F a l +
      ((-1:ℂ)^l.length) • (wick F l * col F false a) := by
  induction l with
  | nil => simp [wick,contractions]
  | cons i l ih =>
    rw [wick,contractions_cons,mul_add,← mul_assoc,through_surplus F h,sub_mul,
      mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,← mul_assoc (col F false a),
      ih,add_mul (surplus F i * wick F l),List.length_cons,pow_succ]
    simp only [mul_add,add_mul,mul_assoc,mul_smul_comm,smul_mul_assoc,smul_smul]
    rw [pass_col F h a i]
    simp only [mul_neg]
    module

#print axioms PairedWords.through_surplus
#print axioms PairedWords.pass_col
#print axioms PairedWords.through_wick

end PairedWords
end
