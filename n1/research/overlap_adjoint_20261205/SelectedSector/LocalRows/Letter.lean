import LocalRows.Matrix

/-! Pack a single value and its tangent together. The inverse letter receives the negative impulse on the right of the adjoint. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

def signed (b : Bool) (q : Mat2 × Mat2) : Mat2 × Mat2 :=
  if b then (q.1,q.2*q.1) else (adj q.1,-(adj q.1*q.2))

theorem smooth_signed (b : Bool) : ContDiff ℝ ∞ (signed b) := by
  cases b
  · exact (adj.contDiff.comp contDiff_fst).prodMk
      (((adj.contDiff.comp contDiff_fst).mul contDiff_snd).neg)
  exact contDiff_fst.prodMk (contDiff_snd.mul contDiff_fst)

def letterCost (N : ℕ) (A : ℝ) :=
  max (lift N (max A (max 1 PatchGap.basisCost)) (smooth_signed true))
    (lift N (max A (max 1 PatchGap.basisCost)) (smooth_signed false))

include ht lt hd in
theorem signed_jet (h : Jet N x t D A (fun y => fundamental (V y q.1)))
    (z : Coordinate n) :
    Jet N x t D (letterCost N A) (fun y => (value (V y) q,tangent (V y) z q)) := by
  have v : Jet N x t D (max 1 PatchGap.basisCost) (fun _ => impulse z q.1) :=
    fixed ht hd (le_max_left _ _) ((PatchGap.impulse_le z q.1).trans (le_max_right _ _))
  have p := ((h.pair ht hd v).post ht lt hd (smooth_signed q.2))
  have a : lift N (max A (max 1 PatchGap.basisCost)) (smooth_signed q.2) ≤ letterCost N A := by
    cases q.2
    · exact le_max_right _ _
    exact le_max_left _ _
  convert p.enlarge ht hd a using 1
  funext y
  simp only [Function.comp_apply,signed,value,tangent]
  split <;> rfl

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.signed
#print axioms XuGap.LocalRows.smooth_signed
#print axioms XuGap.LocalRows.letterCost
#print axioms XuGap.LocalRows.signed_jet
