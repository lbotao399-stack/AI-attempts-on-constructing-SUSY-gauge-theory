import XuGap.Sprint01UniformWard

/-!
# Two independent mixed Words blocks in the original ordered basis

Both blocks have c=3/5, s=4/5. The probe is the first minus coordinate of
the first block, the active slot the last minus coordinate of the second.
This tests an arbitrary skew checker insertion, not a Wilson tangent.
-/
noncomputable section
namespace XuGap.Sprint01.Fixed
open XuGap.Sprint01

abbrev Idx := Fin 8

def edge (a b i j : Idx) : ℂ :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

theorem skew (a b i j : Idx) : edge a b i j = -edge a b j i := by
  unfold edge
  simp only [neg_sub, and_comm]

def c : ℂ := 3/5
def s : ℂ := 4/5

/-- Inverse charge in the (+,+,-,-) block order. -/
def N (i j : Idx) := edge 0 1 i j - edge 2 3 i j + edge 4 5 i j - edge 6 7 i j
def A (i j : Idx) := edge 1 4 i j + edge 6 1 i j
def B (i k : Idx) := ∑ j, N i j * A j k

/-- The centered pair kernel with each *local* empty coefficient divided out. -/
def K (i j : Idx) :=
  s/c * (edge 0 3 i j - edge 1 2 i j + edge 4 7 i j - edge 5 6 i j)
def Z := c^4
def P (i j : Idx) := Z * K i j
def H (j k : Idx) := Z * Readout.pf4 K 2 7 j k

theorem consistent : Kernel N A B where
  skewN j k := by
    unfold N
    rw [skew 0 1 j k, skew 2 3 j k, skew 4 5 j k, skew 6 7 j k]
    ring
  skewA j k := by unfold A; rw [skew 1 4 j k, skew 6 1 j k]; ring
  mult _ _ := rfl

theorem remoteZero (k : Idx) : B 2 k = 0 := by
  simp (config := { decide := true }) [B, Fin.sum_univ_succ, N, A, edge, Idx]

theorem edgeRead (a b : Idx) (F : Idx → Idx → ℂ) :
    contract (edge a b) F = F a b - F b a := by
  unfold contract edge
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, ite_and]

theorem testRead (F : Idx → Idx → ℂ) :
    contract A F = (F 1 4 - F 4 1) + (F 6 1 - F 1 6) := by
  rw [← edgeRead, ← edgeRead]
  simp only [contract, A, add_mul, Finset.sum_add_distrib]

def cubic := contract A H
def contact := singleRow B P 2 7

theorem fixedValues :
    c^2 + s^2 = 1 ∧ N 2 7 = 0 ∧ cubic = 288/625 ∧ contact = -216/625 := by
  have hr := consistent.internal P 2 7
  rw [testRead] at hr
  change _ = -contact at hr
  rw [← neg_eq_iff_eq_neg.mpr hr]
  unfold cubic
  rw [testRead]
  simp (config := { decide := true }) only [H, P, Z, Readout.pf4, K, N, edge, Idx, if_true, if_false]
  norm_num [H, P, Z, Readout.pf4, K, N, s, c, edge, Idx]

theorem fixedPhaseGap :
    -2*cubic + contact = -792/625 ∧ 2*cubic + contact = 72/125 ∧
    -2*cubic + contact ≠ 2*cubic + contact ∧ -cubic + contact ≠ cubic + contact := by
  rw [fixedValues.2.2.1, fixedValues.2.2.2]
  norm_num

end XuGap.Sprint01.Fixed
end

#print axioms XuGap.Sprint01.Fixed.edge
#print axioms XuGap.Sprint01.Fixed.skew
#print axioms XuGap.Sprint01.Fixed.c
#print axioms XuGap.Sprint01.Fixed.s
#print axioms XuGap.Sprint01.Fixed.N
#print axioms XuGap.Sprint01.Fixed.A
#print axioms XuGap.Sprint01.Fixed.B
#print axioms XuGap.Sprint01.Fixed.K
#print axioms XuGap.Sprint01.Fixed.Z
#print axioms XuGap.Sprint01.Fixed.P
#print axioms XuGap.Sprint01.Fixed.H
#print axioms XuGap.Sprint01.Fixed.consistent
#print axioms XuGap.Sprint01.Fixed.remoteZero
#print axioms XuGap.Sprint01.Fixed.edgeRead
#print axioms XuGap.Sprint01.Fixed.testRead
#print axioms XuGap.Sprint01.Fixed.cubic
#print axioms XuGap.Sprint01.Fixed.contact
#print axioms XuGap.Sprint01.Fixed.fixedValues
#print axioms XuGap.Sprint01.Fixed.fixedPhaseGap
