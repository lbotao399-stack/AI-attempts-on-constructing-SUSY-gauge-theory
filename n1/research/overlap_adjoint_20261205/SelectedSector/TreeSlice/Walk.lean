import FrozenLog.Native
import FrozenLog.Directions
import FrozenLog.Constants

/-! Evaluate a signed word as a group element with exactly the same inverse convention and the same initial and terminal vertices. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

def travel (U : Config n) (x : Site n) (p : List Step) :=
  (PatchGap.word_group U (letters x p)).choose

theorem read (U : Config n) (x : Site n) (p : List Step) :
    fundamental (travel U x p) = word U (letters x p) :=
  (PatchGap.word_group U (letters x p)).choose_spec.symm

theorem empty (U : Config n) (x : Site n) : travel U x [] = 1 := by
  apply (show Function.Injective fundamental from ActualSU2HaarU01.mat_injective)
  rw [read,letters,word,fund_one]

theorem cons (U : Config n) (x : Site n) (s : Step) (p : List Step) :
    travel U x (s::p) =
      AxialCopies.orient (letter x s).2 (U (stepRead x s)) * travel U (stepEnd x s) p := by
  apply (show Function.Injective fundamental from ActualSU2HaarU01.mat_injective)
  cases s <;> simp [read,letters,letter,stepRead,word,PatchGap.value,AxialCopies.orient,
    fund_mul,fund_inv]

theorem move (g : Site n → SU2) (U : Config n) (e : endSigned x p = y) :
    travel (gauge g U) x p = transport (g x) (g y) (travel U x p) := by
  apply (show Function.Injective fundamental from ActualSU2HaarU01.mat_injective)
  rw [read,PatchGap.transport_matrix,read,PatchGap.transport_word g U e]

theorem append (U : Config n) (x : Site n) (p q : List Step) :
    travel U x (p++q) = travel U x p * travel U (endSigned x p) q := by
  induction p generalizing x with
  | nil => rw [List.nil_append,empty,one_mul,endSigned]
  | cons s p ih =>
    rw [List.cons_append,cons,cons,ih,endSigned,mul_assoc]

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.travel
#print axioms XuGap.TreeSlice.read
#print axioms XuGap.TreeSlice.empty
#print axioms XuGap.TreeSlice.cons
#print axioms XuGap.TreeSlice.move
#print axioms XuGap.TreeSlice.append
