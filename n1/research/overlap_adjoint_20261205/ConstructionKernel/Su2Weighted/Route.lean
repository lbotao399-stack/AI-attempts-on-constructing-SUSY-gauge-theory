import Su2Weighted.WilsonChart

/-! The four ordered factors of the physical average as a word of at most eight original links. Every letter belongs to its actual cell. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def legPath (x : Site n) (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3) :
    List (Link (n*3)) :=
  if i = 0 then [] else if i = 1 then [(cells n (x,v 0),μ)]
    else [(cells n (x,v 0),μ),(cells n (x,v 1),μ)]

def route (x : Site n) (u : Site 3) : List (Link (n*3)) :=
  legPath x 0 (fun i => (i,0,0,0)) u.1 ++
  legPath x 1 (fun i => (u.1,i,0,0)) u.2.1 ++
  legPath x 2 (fun i => (u.1,u.2.1,i,0)) u.2.2.1 ++
  legPath x 3 (fun i => (u.1,u.2.1,u.2.2.1,i)) u.2.2.2

def word (Z : Links n) (L : List (Link n)) := (L.map Z).prod

theorem leg_actual (U : Config (n*3)) (x : Site n) (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3) :
    word (actual U) (legPath x μ v i) = adMatrix (leg U x μ v i) := by
  unfold legPath leg
  split_ifs <;> simp [word,actual,adjoint_mul,adjoint_one]

theorem word_actual (U : Config (n*3)) (x : Site n) (u : Site 3) :
    word (actual U) (route x u) = adMatrix (tree U x u) := by
  have ha (P R : List (Link (n*3))) :
      word (actual U) (P++R) = word (actual U) P * word (actual U) R := by simp [word]
  simp only [route,tree,ha,leg_actual,adjoint_mul]

theorem route_length (x : Site n) (u : Site 3) : (route x u).length ≤ 8 := by
  have h (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3) : (legPath x μ v i).length ≤ 2 := by
    unfold legPath; split_ifs <;> simp
  unfold route
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _)

theorem route_cell (x : Site n) (u : Site 3) (e : Link (n*3))
    (he : e ∈ route x u) : ((cells n).symm e.1).1 = x := by
  have h (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3)
      (h : e ∈ legPath x μ v i) : ((cells n).symm e.1).1 = x := by
    unfold legPath at h
    split_ifs at h <;> simp at h
    · rw [h]
      simp
    rcases h with rfl|rfl <;> simp
  simp only [route,List.mem_append] at he
  rcases he with ((h₀|h₁)|h₂)|h₃ <;> apply h <;> assumption

end XuGap.Su2Construction.Weighted
end
