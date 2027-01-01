import ReadingFit.Trace
import ReadingFit.Letters

/-! Straight coordinate paths to the four-dimensional integer cube, using a positive link at every step. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open Matrix XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01

abbrev GridLinks := Multi → Fin 4 → SU2
def nextSite (a : Multi) (μ : Fin 4) : Multi := a + Pi.single μ 1

def path (U : GridLinks) (a : Multi) : List (Fin 4) → SU2
  | [] => 1
  | μ::l => U a μ * path U (nextSite a μ) l

def endpoint (a : Multi) (l : List (Fin 4)) : Multi := fun j => a j + l.count j

def gridGauge (g : Multi → SU2) (U : GridLinks) : GridLinks :=
  fun a μ => g a * U a μ * (g (nextSite a μ))⁻¹

theorem step_endpoint (a : Multi) (μ : Fin 4) (l : List (Fin 4)) :
    endpoint (nextSite a μ) l = endpoint a (μ::l) := by
  funext j
  by_cases e : μ = j
  · simp [endpoint,nextSite,e,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · simp [endpoint,nextSite,List.count_cons,Pi.single_apply,e,Ne.symm e]

theorem path_gauge (g : Multi → SU2) (U : GridLinks) (a : Multi) (l : List (Fin 4)) :
    path (gridGauge g U) a l = g a * path U a l * (g (endpoint a l))⁻¹ := by
  induction l generalizing a with
  | nil =>
    rw [show endpoint a [] = a by ext; simp [endpoint],path,path,mul_one,mul_inv_cancel]
  | cons μ l ih =>
    rw [path,path,ih,gridGauge,step_endpoint]
    group

def frame (d : ℕ) (U : GridLinks) : Frames d := fun y => path U 0 (indices (powers y))

theorem frame_gauge (d : ℕ) (g : Multi → SU2) (U : GridLinks) :
    frame d (gridGauge g U) = moved (g 0) (fun y => g (powers y)) (frame d U) := by
  funext y
  have e : endpoint 0 (indices (powers y)) = powers y := by
    funext j
    simp [endpoint,count_indices]
  simp only [frame,moved,path_gauge,e]

theorem frame_one (d : ℕ) : frame d 1 = 1 := by
  have h (a : Multi) (l : List (Fin 4)) : path 1 a l = 1 := by
    induction l generalizing a <;> simp_all [path]
  funext y
  exact h _ _

end ReadingFit

#print axioms ReadingFit.step_endpoint
#print axioms ReadingFit.path_gauge
#print axioms ReadingFit.frame_gauge
#print axioms ReadingFit.frame_one
