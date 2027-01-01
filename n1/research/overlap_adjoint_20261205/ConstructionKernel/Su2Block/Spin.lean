import Su2Block.Collapse

/-! Spin acts on the untouched factor on each side of the cell average. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {m : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ)

theorem spin_right (P : Matrix (Slot m) (Slot n) ℂ) (i : Slot m) (j : Slot n) :
    (P * liftSpin (n:=n) A) i j = ∑ s : Fin 4, P i (j.1,s,j.2.2) * A s j.2.1 := by
  simp [Matrix.mul_apply,liftSpin,Fintype.sum_prod_type,ite_and]

theorem spin_left (P : Matrix (Slot m) (Slot n) ℂ) (i : Slot m) (j : Slot n) :
    (liftSpin (n:=m) A * P) i j = ∑ s : Fin 4, A i.2.1 s * P (i.1,s,i.2.2) j := by
  simp [Matrix.mul_apply,liftSpin,Fintype.sum_prod_type,ite_and]

theorem collapse_spin (n : ℕ) : collapse n * liftSpin (n:=n*3) A = liftSpin (n:=n) A * collapse n := by
  ext i j
  rw [spin_left,spin_right]
  by_cases hx : i.1 = ((cells n).symm j.1).1
  · by_cases hc : i.2.2 = j.2.2
    · simp [collapse,home,Prod.ext_iff,hx,hc,ite_mul,mul_ite,mul_comm]
    simp [collapse,home,Prod.ext_iff,hc]
  simp [collapse,home,Prod.ext_iff,hx]

end XuGap.Su2Construction.Block
end
