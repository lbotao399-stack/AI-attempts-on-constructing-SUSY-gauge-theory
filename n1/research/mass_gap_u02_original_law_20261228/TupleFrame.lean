import XuGap.TupleSlot

/-!
# Charge, chirality and the four signed covariant translations
-/

noncomputable section
open Matrix Equiv
open scoped Kronecker
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem tupleSpin_lift (G : CBlock (Fin 4)) (B : CBlock ChiralPair)
    (h : ∀ s t, G (spinNumber s) (spinNumber t) = B s t) :
    ActualFiniteSU2OverlapU01.liftSpin G = tupleOp n (XuGap.liftSpin n B) := by
  ext i j
  obtain ⟨⟨s,x,a⟩,rfl⟩ := (tupleSlot n).surjective i
  obtain ⟨⟨t,y,b⟩,rfl⟩ := (tupleSlot n).surjective j
  rw [tupleOp_apply,tupleSlot_apply,tupleSlot_apply]
  simp only [ActualFiniteSU2OverlapU01.liftSpin,XuGap.liftSpin,kronecker_apply,Matrix.one_apply,
    Prod.mk.injEq,Equiv.apply_eq_iff_eq,h]
  split_ifs <;> simp

theorem tupleSpin_chir (n : ℕ) [NeZero n] :
    chir = tupleOp n (spinGrade n) :=
  tupleSpin_lift gradingSpin boxChir spinNumber_grade

theorem tupleSpin_charge (n : ℕ) [NeZero n] :
    charge = tupleOp n (chargeForm n) := by
  rw [chargeForm,spinReal,spinGrade,liftSpin_mul,← liftSpin_neg]
  apply tupleSpin_lift
  intro s t
  change (chargeSpin.submatrix spinNumber spinNumber) s t = _
  have he : (spinJ * gradingSpin).submatrix spinNumber spinNumber = boxJ * boxChir := by
    rw [← submatrix_mul_equiv spinJ gradingSpin _ spinNumber,
      show spinJ.submatrix spinNumber spinNumber = boxJ from Matrix.ext spinNumber_real,
      show gradingSpin.submatrix spinNumber spinNumber = boxChir from Matrix.ext spinNumber_grade]
  rw [chargeSpin,neg_mul,← he]
  rfl

theorem tupleConfig_shift (U : BoxGauge n) (i : Fin 4) :
    shift (tupleConfig n U) i = tupleOp n (fullShift U i) := by
  ext a b
  obtain ⟨⟨s,x,c⟩,rfl⟩ := (tupleSlot n).surjective a
  obtain ⟨⟨t,y,d⟩,rfl⟩ := (tupleSlot n).surjective b
  obtain ⟨x,rfl⟩ := (tupleSite n).surjective x
  obtain ⟨y,rfl⟩ := (tupleSite n).surjective y
  rw [tupleOp_apply,tupleSlot_apply,tupleSlot_apply]
  simp only [shift,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,tupleSite_seam,tupleConfig_apply,
    tuple_color,colorFlip_twice,fullShift,kronecker_apply,Matrix.one_apply,
    adjShift,edgeMatrix,of_apply,signedLink,Matrix.smul_apply,smul_eq_mul,← tupleSite_step]
  by_cases h : y = advance x i <;> by_cases g : s = t <;> simp [h,g,eq_comm (a := advance x i)]

end XuGap

#print axioms XuGap.tupleSpin_lift
#print axioms XuGap.tupleSpin_chir
#print axioms XuGap.tupleSpin_charge
#print axioms XuGap.tupleConfig_shift
