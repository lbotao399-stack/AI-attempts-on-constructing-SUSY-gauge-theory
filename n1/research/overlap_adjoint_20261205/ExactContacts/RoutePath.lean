import ExactContacts.LocalCorner

/-!
# Straight segments and ordered paths in the local frame
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def arrive (x : Site n) : List (Fin 4) → Site n
  | [] => x
  | μ::l => arrive (advance x μ) l

def path (U : Config n) (x : Site n) : List (Fin 4) → SU2
  | [] => 1
  | μ::l => U (x,μ) * path U (advance x μ) l

theorem arrive_append (x : Site n) (u v : List (Fin 4)) :
    arrive x (u++v) = arrive (arrive x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons μ t ih => exact ih _

theorem path_append (U : Config n) (x : Site n) (u v : List (Fin 4)) :
    path U x (u++v) = path U x u * path U (arrive x u) v := by
  induction u generalizing x with
  | nil => simp [arrive,path]
  | cons μ t ih => rw [List.cons_append,path,path,arrive,ih,mul_assoc]

theorem arrive_line (m : ℕ) (x : Site n) (μ i : Fin 4) :
    coord (arrive x (List.replicate m μ)) i = coord x i + if i = μ then (m:Fin n) else 0 := by
  induction m generalizing x with
  | zero => simp [arrive]
  | succ m ih =>
    rw [List.replicate_succ,arrive,ih,LatticeMove.coord_advance]
    split <;> simp [add_assoc,add_comm]

theorem arrive_route (x y : Site n) : arrive x (route x y) = y := by
  apply LatticeMove.site_ext
  intro i
  have e (j : Fin 4) : (distance x y j:Fin n) = coord y j - coord x j := by simp [distance]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    simp +decide [route,arrive_append,arrive_line,e,add_sub_cancel]

theorem insert_route (x y : Site n) (μ : Fin 4) (a : distance x y μ+1 < n) :
    ∃ l r : List (Fin 4), route x y = l++r ∧ route x (advance y μ) = l++μ::r := by
  let v := fun i => List.replicate (distance x y i) i
  have h := distance_increment x y μ a
  have e : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · refine ⟨v 0,v 1 ++ v 2 ++ v 3,?_,?_⟩ <;>
      simp +decide [route,v,h,List.replicate_succ',List.append_assoc]
  · refine ⟨v 0 ++ v 1,v 2 ++ v 3,?_,?_⟩ <;>
      simp +decide [route,v,h,List.replicate_succ',List.append_assoc]
  · refine ⟨v 0 ++ v 1 ++ v 2,v 3,?_,?_⟩ <;>
      simp +decide [route,v,h,List.replicate_succ',List.append_assoc]
  · refine ⟨route x y,[],?_,?_⟩ <;>
      simp +decide [route,h,List.replicate_succ',List.append_assoc]

end ExactContacts.Fluctuation
