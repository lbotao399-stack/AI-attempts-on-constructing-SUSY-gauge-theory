import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace MultiScalarAngular
abbrev Ix := Nat
abbrev Tensor4 := Ix → Ix → Ix → Ix → Int
def labels : List Nat := [0,1,2,3]
def tuples4 : List (Nat × Nat × Nat × Nat) :=
  labels.flatMap fun i => labels.flatMap fun j =>
    labels.flatMap fun k => labels.map fun l => (i,j,k,l)
def D : Tensor4 := fun i j k l => if i = j ∧ i = k ∧ i = l then 1 else 0
def S1 : Tensor4 := fun i j k l => if i = j ∧ k = l then 1 else 0
def S2 : Tensor4 := fun i j k l => if i = k ∧ j = l then 1 else 0
def S3 : Tensor4 := fun i j k l => if i = l ∧ j = k then 1 else 0
def sgn2 (i j : Nat) : Int :=
  if i < j then 1 else if i = j then 0 else -1
def epsilon : Tensor4 := fun i j k l =>
  sgn2 i j * sgn2 i k * sgn2 i l * sgn2 j k * sgn2 j l * sgn2 k l
def H6 : Tensor4 := fun i j k l =>
  6 * D i j k l - (S1 i j k l + S2 i j k l + S3 i j k l)
def inner4 (A B : Tensor4) : Int :=
  (tuples4.map fun (i,j,k,l) => A i j k l * B i j k l).sum
theorem extra_norm : inner4 H6 H6 = 72 := by decide
theorem extra_pairings :
    inner4 H6 S1 = 0 ∧ inner4 H6 S2 = 0 ∧ inner4 H6 S3 = 0 := by decide
theorem extra_alternating : inner4 H6 epsilon = 0 := by decide
theorem alternating_norm : inner4 epsilon epsilon = 24 := by decide
theorem pairing_gram :
    inner4 S1 S1 = 16 ∧ inner4 S2 S2 = 16 ∧ inner4 S3 S3 = 16 ∧
    inner4 S1 S2 = 4 ∧ inner4 S1 S3 = 4 ∧ inner4 S2 S3 = 4 := by decide
theorem trace_free :
    (labels.all fun k => labels.all fun l =>
      (labels.map fun i => H6 i i k l).sum == 0) = true := by decide
theorem symmetric :
    (tuples4.all fun (i,j,k,l) =>
      H6 i j k l == H6 j i k l && H6 i j k l == H6 i k j l &&
      H6 i j k l == H6 i j l k) = true := by decide
#print axioms extra_norm
#print axioms extra_pairings
#print axioms extra_alternating
#print axioms alternating_norm
#print axioms pairing_gram
#print axioms trace_free
#print axioms symmetric
end MultiScalarAngular
