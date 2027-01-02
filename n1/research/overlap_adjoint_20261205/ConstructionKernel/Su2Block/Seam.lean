import Su2Block.Cells

/-! Consecutive links and the antiperiodic sign in all four directions. Only the last piece can wind. -/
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

variable [NeZero n]

theorem fin_internal (x : Fin n) (i j : Fin 3) (h : i.val+1 = j.val) :
    finProdFinEquiv (x,i) + 1 = finProdFinEquiv (x,j) := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,
    Fin.val_one',Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
  dsimp
  split <;> omega

theorem fin_wrap (x : Fin n) :
    finProdFinEquiv (x,(2:Fin 3)) + 1 = finProdFinEquiv (x+1,(0:Fin 3)) := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,
    Fin.val_one',Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
  change (if n*3 ≤ 2+3*x.val+1 then 2+3*x.val+1-n*3 else 2+3*x.val+1) =
    0+3*(x+1).val
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases h : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  rw [show x.val + 1 = n by omega,Nat.mod_self]
  split <;> omega

theorem internal (e : Link n) (i j : Fin 3) (h : i.val+1 = j.val) :
    advance (piece e i).1 e.2 = (piece e j).1 := by
  rcases e with ⟨⟨x,y,z,w⟩,μ⟩
  fin_cases μ <;>
    simp [advance,piece,cells,axis,fin_internal _ i j h,Equiv.prodProdProdComm]

theorem last (e : Link n) :
    advance (piece e 2).1 e.2 = cells n (advance e.1 e.2,0) := by
  rcases e with ⟨⟨x,y,z,w⟩,μ⟩
  fin_cases μ <;>
    simp [advance,piece,cells,axis,fin_wrap,Equiv.prodProdProdComm]

omit [NeZero n] in
theorem cut (e : Link n) (i : Fin 3) :
    spinSeam (piece e i).1 e.2 = if i = 2 then spinSeam e.1 e.2 else 1 := by
  rw [spinSeam,piece,cell_coord,finProdFinEquiv_apply_val,spinSeam]
  simp only [axis_self]
  split_ifs <;> first | rfl | omega

omit [NeZero n] in
theorem cuts (e : Link n) :
    spinSeam (piece e 0).1 e.2 * spinSeam (piece e 1).1 e.2 * spinSeam (piece e 2).1 e.2 =
      spinSeam e.1 e.2 := by
  simp [cut]

end XuGap.Su2Construction.Block
end
