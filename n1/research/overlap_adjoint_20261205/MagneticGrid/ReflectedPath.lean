import RegularDifference
import Shortest

/-!
# The exact ordered signed path in the reflected coordinate frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {h : ℝ} {W : E →ₗ[ℂ] E} {u v : E}
variable {T : Directions E} {G : ℝ}
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)

def turnStep (s : Step) : Step := if s.1=2 then opposite s else s
def readPath (z : Index) := (shortest (winding z)).map turnStep

theorem turned_vector (s : Step) (i : Fin 4) :
    stepVector (turnStep s) i = if i=2 then -stepVector s i else stepVector s i := by
  rcases s with ⟨j,b⟩
  cases b <;> by_cases hi : i=j <;> by_cases hj : j=2 <;> by_cases ht : i=2 <;>
    simp_all [stepVector,turnStep,opposite]

theorem turned_sum (l : List Step) (i : Fin 4) :
    displacement stepVector (l.map turnStep) i =
      if i=2 then -displacement stepVector l i else displacement stepVector l i := by
  induction l with
  | nil => simp [displacement]
  | cons s l ih =>
    have e (a : Step) (t : List Step) : displacement stepVector (a::t) i =
        stepVector a i + displacement stepVector t i := by simp [displacement]
    rw [List.map_cons,e,e,turned_vector,ih]
    split_ifs <;> ring

theorem read_end (z : Index) : displacement stepVector (readPath z) = z := by
  funext i
  rw [readPath,turned_sum,shortest_end,reflected_entry]
  split <;> simp

theorem read_length (z : Index) : ((readPath z).length : ℝ) = indexLength z := by
  rw [readPath,List.length_map,shortest_length,reflected_length]

def moveOne (T : Directions E) (s : Step) := if s.2 then T s.1 else (T s.1).symm

def ride (T : Directions E) : List Step → UnitaryStep E
  | [] => LinearIsometryEquiv.refl ℂ E
  | s::l => (ride T l).trans (moveOne T s)

theorem ride_nil (T : Directions E) (u : E) : ride T [] u = u := rfl

theorem ride_cons (T : Directions E) (s : Step) (l : List Step) (u : E) :
    ride T (s::l) u = moveOne T s (ride T l u) := rfl

def linearSteps (Y : Fin 4 → E) : List Step → E
  | [] => 0
  | s::l => (dir s:ℂ) • Y s.1 + linearSteps Y l

theorem steps_sum (Y : Fin 4 → E) (l : List Step) :
    linearSteps Y l = ∑ i, (displacement stepVector l i:ℂ) • Y i := by
  induction l with
  | nil => simp [linearSteps,displacement]
  | cons s l ih =>
    have t : displacement stepVector (s::l) = stepVector s + displacement stepVector l := by
      simp [displacement]
    rw [linearSteps,ih,t]
    simp only [Pi.add_apply,Int.cast_add,add_smul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single s.1]
    · simp [stepVector,dir]
    · intro i _ e
      simp [stepVector,e]
    · simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turned_vector
#print axioms XuGap.MagneticGrid.turned_sum
#print axioms XuGap.MagneticGrid.read_end
#print axioms XuGap.MagneticGrid.read_length
#print axioms XuGap.MagneticGrid.ride_nil
#print axioms XuGap.MagneticGrid.ride_cons
#print axioms XuGap.MagneticGrid.steps_sum
