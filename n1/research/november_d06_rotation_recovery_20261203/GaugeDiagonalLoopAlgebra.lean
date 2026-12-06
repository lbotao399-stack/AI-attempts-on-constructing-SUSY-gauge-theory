import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic
namespace GaugeDiagonalLoopAlgebra
def subsets : List Int → List (List Int)
  | [] => [[]]
  | x :: xs => let ys := subsets xs; ys ++ ys.map (x :: ·)
def bladeStep (ms : Nat × Int) (k : Int) : Nat × Int :=
  let j := k.natAbs - 1
  let n := ((List.range 4).filter (fun i => decide (j < i) && ms.1.testBit i)).length
  let sign : Int := if n % 2 = 0 then 1 else -1
  let c : Int := if k < 0 then -1 else 1
  (Nat.xor ms.1 (2^j), ms.2*sign*c)
def traceBlade (xs : List Int) : Int :=
  let ms := xs.foldl bladeStep (0,1)
  if ms.1 = 0 then 4*ms.2 else 0
def spinTrace (xs : List Int) : Int := ((subsets xs).map traceBlade).sum
def P : List Int := [1,-2,-1,2]
def Q : List Int := [2,-1,-2,1]
def revWord (xs : List Int) : List Int := xs.reverse.map (-·)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem single_plaquette : spinTrace P = -8 ∧ spinTrace Q = -8 ∧
    spinTrace (revWord P) = -8 ∧ spinTrace (revWord Q) = -8 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem connected_spin_traces :
    spinTrace (P ++ Q) = 64 ∧ spinTrace (P ++ revWord Q) = -32 ∧
    spinTrace (revWord P ++ Q) = -32 ∧ spinTrace (revWord P ++ revWord Q) = 64 := by decide
theorem spin_orientation_sum : (64-32-32+64:ℚ)/2^8 = 1/4 := by norm_num
theorem connected_coeff : -(1/2:ℚ)*(1/4)*(1/3) = -1/24 := by norm_num
theorem disconnected_cancels : (1/2:ℚ)^2-1/24-(1/2)^2 = -1/24 := by norm_num
theorem raw_coeff : (1/2:ℚ)^2-1/24 = 5/24 := by norm_num
#print axioms single_plaquette
#print axioms connected_spin_traces
#print axioms spin_orientation_sum
#print axioms connected_coeff
#print axioms disconnected_cancels
#print axioms raw_coeff
end GaugeDiagonalLoopAlgebra
