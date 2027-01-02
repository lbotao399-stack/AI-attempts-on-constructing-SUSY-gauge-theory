import Su2Iteration.Levels
import Su2Block.Seam

/-! At depth j the coarse variable is an ordered product of exactly three to the power j consecutive original links with the original winding sign. -/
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

def expandEdges (L : List (Link n)) : List (Link (n*3)) :=
  L.flatMap fun e => [piece e 0,piece e 1,piece e 2]

theorem expand_count (L : List (Link n)) : (expandEdges L).length = L.length * 3 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold expandEdges at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem expand_prod {G : Type} [Monoid G] (f : Link (n*3) → G) (L : List (Link n)) :
    ((expandEdges L).map f).prod =
      (L.map (fun e => f (piece e 0) * f (piece e 1) * f (piece e 2))).prod := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold expandEdges at *
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]

inductive Walk {n : ℕ} [NeZero n] (μ : Fin 4) : Site n → List (Link n) → Site n → Prop
  | empty (x) : Walk μ x [] x
  | step {x L y} : Walk μ (advance x μ) L y → Walk μ x ((x,μ)::L) y

def origin (x : Site n) : Site (n*3) := cells n (x,0)

theorem Walk.expand [NeZero n] {μ : Fin 4} {x y : Site n} {L : List (Link n)}
    (h : Walk μ x L y) : Walk μ (origin x) (expandEdges L) (origin y) := by
  induction h with
  | empty => exact .empty _
  | @step x L y _ ih =>
    have h0 : origin x = (piece (x,μ) 0).1 := by simp [origin,piece,axis_zero]
    rw [h0]
    change Walk μ _ (piece (x,μ) 0 :: piece (x,μ) 1 :: piece (x,μ) 2 :: expandEdges L) _
    apply Walk.step
    rw [internal (x,μ) 0 1 rfl]
    apply Walk.step
    rw [internal (x,μ) 1 2 rfl]
    apply Walk.step
    rw [last (x,μ)]
    exact ih

variable (r : FixedRegulator)

def corner : (j : ℕ) → Site r.geometry.n → Site (period r j)
  | 0, x => x
  | j+1, x => origin (corner j x)

def edges : (j : ℕ) → Link r.geometry.n → List (Link (period r j))
  | 0, e => [e]
  | j+1, e => expandEdges (edges j e)

variable (j : ℕ) (e : Link r.geometry.n)

theorem edges_count : (edges r j e).length = 3^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [edges,expand_count,ih,pow_succ]

theorem edges_walk :
    Walk e.2 (corner r j e.1) (edges r j e) (corner r j (advance e.1 e.2)) := by
  induction j with
  | zero => exact .step (.empty _)
  | succ j ih => exact ih.expand

theorem edges_path (U : Config (period r j)) :
    ((edges r j e).map U).prod = coarsen r j U e := by
  induction j with
  | zero => simp [edges,coarsen]
  | succ j ih =>
    rw [edges,expand_prod]
    exact ih (path (n:=period r j) U)

theorem edges_sign :
    ((edges r j e).map (fun f => spinSeam f.1 f.2)).prod = spinSeam e.1 e.2 := by
  induction j with
  | zero => simp [edges]
  | succ j ih =>
    rw [edges,expand_prod]
    have he (f : Link (period r j)) :
        spinSeam (piece f 0).1 (piece f 0).2 * spinSeam (piece f 1).1 (piece f 1).2 *
        spinSeam (piece f 2).1 (piece f 2).2 = spinSeam f.1 f.2 := cuts f
    simp only [he]
    exact ih

end XuGap.Su2Construction.Block
end
