import PairedWords.WickPull

/-! Evaluate the actual free-algebra contact subtraction. The identity takes place before integrating links or taking limits. -/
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

theorem read_orderWord (h : Filled F occupation) (l : List (Slot n)) :
    readObs F true (orderWord l) = wick F l := by
  induction l using orderWord.induct with
  | case1 => simp [orderWord,wick]
  | case2 i l ih he =>
    rw [orderWord,map_sub,map_mul,map_sum,ih,read_slot,wick]
    simp only [map_smul,he]
    change _ - contractions F i l = _
    rw [surplus,sub_mul,through_wick F h]
    abel

variable [NeZero n]

theorem past_centered (h : Filled F occupation) (i : Slot n) (l : List (Slot n)) :
    col F false i * readObs F false (mon l) =
      ((-1:ℂ)^l.length) • (readObs F false (mon l) * col F false i) := by
  induction l with
  | nil => simp [mon_nil]
  | cons j l ih =>
    rw [mon_cons,map_mul,read_slot,← mul_assoc,pass_col F h i j,neg_mul,mul_assoc,ih,
      mul_smul_comm,List.length_cons,pow_succ,mul_neg_one,neg_smul,mul_assoc]

theorem wick_bra (h : Filled F occupation) (l : List (Slot n)) (T : A) :
    F.vacuum (wick F l * T) = F.vacuum (readObs F false (mon l) * T) := by
  induction l generalizing T with
  | nil => simp [wick,mon_nil]
  | cons i l ih =>
    rw [wick,add_mul,map_add,mul_assoc,surplus_kills F h,zero_add,smul_mul_assoc,map_smul,
      mul_assoc,ih,mon_cons,map_mul (readObs F false),read_slot,past_centered F h,smul_mul_assoc,map_smul,mul_assoc]

theorem contact_reading (h : Filled F occupation) (P : Obs n) (T : A) :
    F.vacuum (readObs F true (order P) * T) = F.vacuum (readObs F false P * T) := by
  induction (mem_mon P) using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,rfl⟩ := hp
    rw [order_mon,read_orderWord F h,wick_bra F h]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,add_mul,hx,hy]
  | smul c x _ hx => simp only [map_smul,smul_mul_assoc,hx]

#print axioms PairedWords.read_orderWord
#print axioms PairedWords.past_centered
#print axioms PairedWords.wick_bra
#print axioms PairedWords.contact_reading

end PairedWords
end
