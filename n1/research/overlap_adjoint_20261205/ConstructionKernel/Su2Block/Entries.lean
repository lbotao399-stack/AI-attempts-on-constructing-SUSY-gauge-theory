import Su2Block.Coisometry

/-! The kernel at any fine site, including color transport and the physical factor in every dimension. -/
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

open SeaRoots ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01
open ActualU1SourceWellDefinedU01

theorem frame_entry (g : Frames n) (i j : Slot n) :
    frame g i j = if j.1 = i.1 ∧ i.2.1 = j.2.1 then
      (adjColor (g i.1) i.2.2 j.2.2 : ℂ) else 0 := by
  simp [frame,blockShift,fiberColor,adMatrix,Matrix.kronecker,Matrix.kroneckerMap,
    Matrix.one_apply,ite_and,ite_mul]

theorem average_entry (U : Config (n*3)) (i : Slot n) (j : Slot (n*3)) :
    average U i j =
      if i.1 = ((cells n).symm j.1).1 ∧ i.2.1 = j.2.1 then
        (1/9:ℂ) * (adjColor (transport U j.1) i.2.2 j.2.2 : ℂ) else 0 := by
  rw [average,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type,Fintype.sum_eq_single j.2.1]
    · rw [Fintype.sum_eq_single i.2.2]
      · simp only [frame_entry,collapse,home,Prod.ext_iff,ite_true,and_self,and_true,ite_mul,zero_mul]
      intro b hb
      simp [collapse,home,Prod.ext_iff,hb.symm]
    intro s hs
    simp [frame_entry,hs]
  intro y hy
  simp [frame_entry,hy.symm]

theorem average_cell (U : Config (n*3)) (x y : Site n) (u : Site 3)
    (s t : Fin 4) (i j : Fin 3) :
    average U (x,s,i) (cells n (y,u),t,j) =
      if x = y ∧ s = t then (1/9:ℂ) * (adjColor (tree U y u) i j : ℂ) else 0 := by
  simp [average_entry,transport_tree]

theorem average_continuous (n : ℕ) : Continuous (average (n:=n)) := by
  apply continuous_matrix
  intro i j
  simp only [average_entry]
  split_ifs
  · have ht : Continuous (fun U : Config (n*3) => transport U j.1) :=
      (continuous_apply j.1).comp (transport_continuous n)
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((adjColor_continuous _ _).comp ht))
  exact continuous_const

end XuGap.Su2Construction.Block
end
