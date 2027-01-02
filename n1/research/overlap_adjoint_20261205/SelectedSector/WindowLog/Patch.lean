import WindowLog.Colors

/-! All three colors use a single principal window at the physical midpoint. Its local contribution is the trace of one diagonal block of the real spectral logarithm. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPhysicalWindowResidual851 Matrix Filter MeasureTheory Set
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster)
open scoped Matrix.Norms.Operator

variable {l m : ℕ} [NeZero l] [NeZero m]
    {A : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ} {r M B q : ℝ}
    (p : A.PosDef) (hr : 0 ≤ r)

def patchColors (l m : ℕ) [NeZero l] [NeZero m] {r : ℝ} (hr : 0 ≤ r)
    (x : Link (l*m)) : Fin 3 ↪ (roster l m r hr).patch (x,0) where
  toFun c := ⟨(x,c),(roster l m r hr).center (x,c)⟩
  inj' := by intro c d e; exact congrArg (fun i => i.val.2) e

def restrictedTrace {G : Type} [DecidableEq G] {Y : Matrix G G ℝ}
    (a : Y.PosDef) (O : NativeWindowRoster G) (i : G) (f : Fin 3 ↪ O.patch i) :=
  ((reading (patch_pos a O i).1 Real.log).submatrix f f).trace

def patchTrace (p : A.PosDef) (hr : 0 ≤ r) (x : Link (l*m)) :=
  restrictedTrace p (roster l m r hr) (x,0) (patchColors l m hr x)

theorem patch_eq (x : Link (l*m)) :
    patchTrace p hr x = ∑ c, localLog p (roster l m r hr) (x,c) := by
  rfl

include p hr in
theorem physical_det (h : Bound A (roster l m r hr) M B q) :
    Real.log A.det = (∑ x, patchTrace p hr x) -
      ∑ x, ∑' n, (-1:ℝ)^(n+1) * ∫ u in Ioi 0,
        blockTrace (actualRtilde A (roster l m r hr) u *
          actualDefect A (roster l m r hr) u ^ (n+1)) x := by
  exact blocks_det p h

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.patchColors
#print axioms XuGap.WindowLog.restrictedTrace
#print axioms XuGap.WindowLog.patchTrace
#print axioms XuGap.WindowLog.patch_eq
#print axioms XuGap.WindowLog.physical_det
