import Su2Iteration.Products
import Su2Iteration.Paths

/-! Entry by entry the transport follows the actual nested trees. Disjoint parents leave precisely one site path in the matrix product. -/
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

open SeaRoots ActualU1AdjointAlgebraU01
variable (r : FixedRegulator)

def ancestor : (j : ℕ) → Site (period r j) → Site r.geometry.n
  | 0, y => y
  | j+1, y => ancestor j (((cells (period r j)).symm y).1)

def route : (j : ℕ) → Config (period r j) → Site (period r j) → SU2
  | 0, _, _ => 1
  | j+1, U, y => route j (path (n:=period r j) U) (((cells (period r j)).symm y).1) *
      transport (n:=period r j) U y

theorem column_step (A : Matrix (Slot l) (Slot n) ℂ) (U : Config (n*3))
    (i : Slot l) (y : Site (n*3)) (t : Fin 4) (k : Fin 3) :
    (A * average U) i (y,t,k) =
      ∑ v : Fin 3, A i (((cells n).symm y).1,t,v) * (1/9 * adMatrix (transport U y) v k) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single ((cells n).symm y).1]
  · rw [Fintype.sum_prod_type,Fintype.sum_eq_single t]
    · simp only [average_entry,ite_true,and_self,adMatrix]
    intro s hs
    simp [average_entry,hs]
  intro x hx
  simp [average_entry,hx]

theorem hierarchical_entry (j : ℕ) (U : Config (period r j))
    (x : Site r.geometry.n) (y : Site (period r j)) (s t : Fin 4) (i k : Fin 3) :
    hierarchical r j U (x,s,i) (y,t,k) =
      if x = ancestor r j y ∧ s = t then
        (1/9:ℂ)^j * adMatrix (route r j U y) i k else 0 := by
  induction j generalizing k with
  | zero =>
    simp only [hierarchical,route,ancestor,adjoint_one,Matrix.one_apply,Prod.ext_iff,pow_zero,one_mul]
    simp [ite_and]
  | succ j ih =>
    rw [hierarchical,column_step,route,ancestor,adjoint_mul,Matrix.mul_apply]
    simp only [ih]
    split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [pow_succ]
      ring
    simp

theorem coarsen_gauge (j : ℕ) (g : Frames (period r j)) (U : Config (period r j)) :
    coarsen r j (SeaRoots.gauge g U) =
      SeaRoots.gauge (g ∘ corner r j) (coarsen r j U) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [coarsen,path_gauge,ih]
    rfl

theorem dilation_gauge (j : ℕ) (g : Frames (period r j)) (U : Config (period r j)) :
    dilation r j (SeaRoots.gauge g U) * frame g =
      frame (g ∘ corner r j) * dilation r j U := by
  induction j with
  | zero =>
    simp only [period,refined,dilation,corner,Function.comp_def,Matrix.one_mul,Matrix.mul_one]
  | succ j ih =>
    rw [dilation,Matrix.mul_assoc,mean_gauge,path_gauge,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
    rfl

end XuGap.Su2Construction.Block
end
