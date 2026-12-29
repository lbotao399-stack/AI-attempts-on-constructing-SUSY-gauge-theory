import XuGap.Sprint01MeasuredCAR

/-!
# Skew contraction of the three active fields against one distant probe

The source coefficient N=C⁻¹ is skew. P is an arbitrary raw two-slot
coefficient. Only N(w,i) is set to zero. No zero rows of B are assumed.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset Readout
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {I : Type} [Fintype I]

def contract (A H : I → I → ℂ) : ℂ := ∑ k, ∑ j, A j k * H j k

def dotRow (B : I → I → ℂ) (a : I) (u : I → ℂ) : ℂ := ∑ k, B a k * u k

def tr (B : I → I → ℂ) : ℂ := ∑ k, B k k

def singleRow (B P : I → I → ℂ) (w i : I) : ℂ :=
  tr B * P w i - 2 * dotRow B i (P w)

structure Kernel (N A B : I → I → ℂ) : Prop where
  skewN : ∀ j k, N j k = -N k j
  skewA : ∀ j k, A j k = -A k j
  mult : ∀ a k, ∑ j, N a j * A j k = B a k

variable {N A B : I → I → ℂ}

namespace Kernel
variable (h : Kernel N A B)
include h

theorem twoLeg (a : I) (u : I → ℂ) :
    contract A (fun j k => N a j * u k - N a k * u j) = 2 * dotRow B a u := by
  have fst : ∑ k, ∑ j, A j k * (N a j * u k) = dotRow B a u := by
    unfold dotRow
    apply sum_congr rfl
    intro k _
    rw [← h.mult, sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  have snd : ∑ k, ∑ j, A j k * (N a k * u j) = -dotRow B a u := by
    rw [sum_comm, ← fst]
    simp only [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    rw [h.skewA k j, neg_mul]
  unfold contract
  simp only [mul_sub, sum_sub_distrib, fst, snd]
  ring

theorem traceLeg (x : ℂ) :
    contract A (fun j k => N j k * x) = -(tr B * x) := by
  unfold contract tr
  rw [sum_mul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [← h.mult, sum_mul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [h.skewN j k]
  ring

theorem internal (P : I → I → ℂ) (w i : I) :
    contract A (fun j k => N i j * P w k - N i k * P w j + N j k * P w i) =
      -singleRow B P w i := by
  have eq := h.twoLeg i (P w)
  have et := h.traceLeg (P w i)
  unfold contract at *
  simp only [mul_add, sum_add_distrib, eq, et, singleRow]
  ring

theorem allSingles (P : I → I → ℂ) (w i : I) (hw : N w i = 0) :
    contract A (fun j k => singles N P w i j k) =
      -singleRow B P w i - 2 * dotRow B w (P i) := by
  rw [← h.internal, ← h.twoLeg]
  unfold contract Readout.singles
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [hw]
  ring

theorem allDoubles (w i : I) (hw : N w i = 0) :
    contract A (fun j k => pf4 N w i j k) = -(2 * dotRow B w (N i)) := by
  rw [← h.twoLeg]
  unfold contract pf4
  simp only [← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [hw]
  ring

/-- q is deliberately outside this formula. The checker uses A/2. -/
theorem reduceFour (P H : I → I → ℂ) (z r : ℂ) (w i : I) (hw : N w i = 0) :
    contract A (fun j k => r^2 * H j k + r * singles N P w i j k + pf4 N w i j k * z) =
      r^2 * contract A H - r * singleRow B P w i -
        2 * r * dotRow B w (P i) - 2 * dotRow B w (N i) * z := by
  calc
    _ = r^2 * contract A H + r * contract A (fun j k => singles N P w i j k) +
        contract A (fun j k => pf4 N w i j k) * z := by
      unfold contract
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [h.allSingles P w i hw, h.allDoubles w i hw]; ring

end Kernel

variable {n : ℕ} [NeZero n]

theorem overlapKernel (e : Even n) (D' : Op n)
    (hD : ∀ j k, (charge (n := n) * D' : Op n) j k = -(charge (n := n) * D' : Op n) k j) :
    Kernel (measured e).N (fun j k => (charge (n := n) * D' : Op n) j k) (fun a k => D' a k) where
  skewN j k := by
    have hs := congrArg (fun M : Op n => M k j) charge_transpose
    change charge j k = -charge k j at hs
    change -charge j k = -(-charge k j)
    rw [hs]
  skewA := hD
  mult a k := by
    change ((-charge (n := n)) * (charge (n := n) * D' : Op n) : Op n) a k = D' a k
    rw [← mul_assoc, charge_inverse, one_mul]

/-- The actual undivided physical four-field read, including all distant contacts. -/
theorem measuredContraction (e : Even n) (U : Config n) (D' : Op n)
    (hD : ∀ j k, (charge (n := n) * D' : Op n) j k = -(charge (n := n) * D' : Op n) k j)
    (w i : Slot n) (hw : charge w i = 0) :
    let d := measured e
    let v := original U
    let A := fun j k => (charge (n := n) * D' : Op n) j k
    let B := fun j k => D' j k
    contract A (fun j k => fieldWord U masslessTuning 4
      ![unitRow w, unitRow i, unitRow j, unitRow k]) =
    contract A (d.four v w i) - singleRow B (d.pair v) w i -
      2 * dotRow B w (d.pair v i) - 2 * dotRow B w (d.N i) * d.L v := by
  have sep : (measured e).N w i = 0 := by change -charge w i = 0; rw [hw, neg_zero]
  have hc := (overlapKernel e D' hD).reduceFour ((measured e).pair (original U))
    ((measured e).four (original U) w i) ((measured e).L (original U)) 1 w i sep
  simp only [one_pow, one_mul, mul_one] at hc
  dsimp only
  simp_rw [originalFour e]
  exact hc

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.contract
#print axioms XuGap.Sprint01.dotRow
#print axioms XuGap.Sprint01.tr
#print axioms XuGap.Sprint01.singleRow
#print axioms XuGap.Sprint01.Kernel
#print axioms XuGap.Sprint01.Kernel.twoLeg
#print axioms XuGap.Sprint01.Kernel.traceLeg
#print axioms XuGap.Sprint01.Kernel.internal
#print axioms XuGap.Sprint01.Kernel.allSingles
#print axioms XuGap.Sprint01.Kernel.allDoubles
#print axioms XuGap.Sprint01.Kernel.reduceFour
#print axioms XuGap.Sprint01.overlapKernel
#print axioms XuGap.Sprint01.measuredContraction
