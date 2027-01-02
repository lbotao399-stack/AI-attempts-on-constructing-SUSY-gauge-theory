import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option maxRecDepth 8000
set_option maxHeartbeats 300000
namespace XuGap.ActualNativeAdditiveAxialCurl851
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]
abbrev Cochain (n : ℕ) := Link n → ℝ

/-- The literal linear four-link plaquette row in native positive coordinates. -/
def curl (a : Cochain n) (x : Site n) (j i : Fin 4) : ℝ :=
  a (x,j) + a (advance x j,i) - a (advance x i,j) - a (x,i)

theorem advance_comm (x : Site n) (j i : Fin 4) :
    advance (advance x j) i = advance (advance x i) j := by
  fin_cases j <;> fin_cases i <;> simp [advance]

/-- The actual positive ordered steps of the lifted local path,
periodized using the original native advance (multiplicity retained). -/
def pathEnd (x : Site n) : List (Fin 4) → Site n
  | [] => x
  | i::p => pathEnd (advance x i) p

def pathSum (a : Cochain n) (x : Site n) : List (Fin 4) → ℝ
  | [] => 0
  | i::p => a (x,i) + pathSum a (advance x i) p

/-- Every actual elementary square passed when moving one positive edge
through the given path, with its literal current native anchor. -/
def pathCurl (a : Cochain n) (x : Site n) (j : Fin 4) : List (Fin 4) → ℝ
  | [] => 0
  | i::p => curl a x j i + pathCurl a (advance x i) j p

theorem pathEnd_advance (x : Site n) (j : Fin 4) (p : List (Fin 4)) :
    pathEnd (advance x j) p = advance (pathEnd x p) j := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    simp only [pathEnd]
    rw [advance_comm x j i]
    exact ih (advance x i)

theorem pathEnd_append (x : Site n) (p q : List (Fin 4)) :
    pathEnd x (p++q)=pathEnd (pathEnd x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append,pathEnd]
    exact ih (advance x i)

theorem pathSum_append (a : Cochain n) (x : Site n) (p q : List (Fin 4)) :
    pathSum a x (p++q)=pathSum a x p+pathSum a (pathEnd x p) q := by
  induction p generalizing x with
  | nil => simp [pathSum,pathEnd]
  | cons i p ih =>
    simp only [List.cons_append,pathSum,pathEnd]
    rw [ih (advance x i),add_assoc]

/-- Exact signed elementary curl telescope for moving a literal edge
through a whole ordered path, on the original finite torus. -/
theorem pathStokes (a : Cochain n) (x : Site n) (j : Fin 4) (p : List (Fin 4)) :
    a (x,j)+pathSum a (advance x j) p-pathSum a x p-a (pathEnd x p,j)
      = pathCurl a x j p := by
  induction p generalizing x with
  | nil => simp [pathSum,pathEnd,pathCurl]
  | cons i p ih =>
    simp only [pathSum,pathEnd,pathCurl,curl]
    rw [advance_comm x j i]
    have he := ih (advance x i)
    linarith

/-- Exact actual axial row: insert the forward edge j at its
ordered coordinate position, after pre and before subsequent axes.
The difference from the endpoint link is the stated full curl ledger. -/
theorem axialRow (a : Cochain n) (x : Site n) (j : Fin 4)
    (pre tail : List (Fin 4)) :
    a (pathEnd x (pre++tail),j) -
      (pathSum a x (pre++j::tail)-pathSum a x (pre++tail)) =
      -pathCurl a (pathEnd x pre) j tail := by
  rw [pathEnd_append, pathSum_append, pathSum_append]
  simp only [pathSum]
  have he := pathStokes a (pathEnd x pre) j tail
  linarith

/-- Actual native ordered positive axial segments x0,...,x3.
For each e_j the inserted unit is exactly at the original j order.
No numerical shortest-displacement choice discards winding labels. -/
def fourAxis (x0 x1 x2 x3 : ℕ) : List (Fin 4) :=
  List.replicate x0 0 ++ List.replicate x1 1 ++
    List.replicate x2 2 ++ List.replicate x3 3

/-- A true additive gradient integrates to the actual endpoint difference. -/
def gradient (u : Site n → ℝ) : Cochain n :=
  fun l => u (advance l.1 l.2) - u l.1

theorem pathSum_gradient (u : Site n → ℝ) (x : Site n) (p : List (Fin 4)) :
    pathSum (gradient u) x p=u (pathEnd x p)-u x := by
  induction p generalizing x with
  | nil => simp [pathSum,pathEnd]
  | cons i p ih =>
    simp only [pathSum,pathEnd,gradient]
    rw [ih (advance x i)]
    ring

end XuGap.ActualNativeAdditiveAxialCurl851
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.advance_comm
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.pathEnd_advance
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.pathEnd_append
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.pathSum_append
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.pathStokes
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.axialRow
#print axioms XuGap.ActualNativeAdditiveAxialCurl851.pathSum_gradient
