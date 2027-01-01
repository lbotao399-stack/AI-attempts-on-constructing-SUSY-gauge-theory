import ColumnTwist.Product

/-! Two plus-spin letters at one site. The subtracted scalar is indispensable even at the identity right factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
open OrderedIndex LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
namespace ColumnTwist

open LatticeDag.Exchange
variable {n : ℕ} [NeZero n]

theorem order_two (i j : Slot n) :
    order (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) =
      FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j - contact i j • (1 : Obs n) := by
  have e := order_mon [i,j]
  simpa [mon_cons,mon_nil,orderWord,Fin.sum_univ_one] using e

omit [NeZero n] in
theorem pair_sign (i j : Slot n)
    (s : i.2.1.val < 2) (t : j.2.1.val < 2) :
    twist n Complex.I (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) =
      (-1:ℂ) • (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) := by
  rw [map_mul,quarter_letter,quarter_letter,smul_mul_smul_comm]
  simp [spinPhase,s,t,Complex.I_mul_I]

omit [NeZero n] in
theorem touch (x : Site n) (c : Fin 3) :
    contact (x,0,c) (x,1,c) = -1 := by
  norm_num [contact,charge,liftSpin,spin_contact,partner,takeD,takeC,orientation]

theorem raw_touch (i j : Slot n) (s : i.2.1.val < 2) (t : j.2.1.val < 2) :
    (vacuumF n).vacuum (readObs (vacuumF n) true
      (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j)) = contact i j := by
  have a := rotate_contact (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) 1
  rw [pair_sign i j s t,map_smul,map_smul,mul_one,mul_one,map_smul,smul_eq_mul] at a
  have e (M : Mat (State (Slot n))) :
      (vacuumF n).vacuum (turn M) = (vacuumF n).vacuum M := fixed_read M _
  rw [e,order_two,map_sub,map_smul,map_one,map_sub,map_smul,
    (bit_filled _).normalized,smul_eq_mul,mul_one] at a
  linear_combination a / 2

end ColumnTwist

#print axioms ColumnTwist.order_two
#print axioms ColumnTwist.pair_sign
#print axioms ColumnTwist.touch
#print axioms ColumnTwist.raw_touch
