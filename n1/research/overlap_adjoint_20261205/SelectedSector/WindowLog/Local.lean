import WindowLog.Integral

/-! The diagonal entry of the assembled resolvent is exactly the center entry of its own window, with the same identity shift. Compare its integral with the full logarithm. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

open Set

def patch (A : Matrix G G ℝ) (O : NativeWindowRoster G) (i : G) :=
  actualWindow A (O.embed i)

omit [Fintype G] [DecidableEq G] in
theorem patch_pos (p : A.PosDef) (O : NativeWindowRoster G) (i : G) :
    (patch A O i).PosDef := p.submatrix (O.embed i).injective

def localLog (p : A.PosDef) (O : NativeWindowRoster G) (i : G) :=
  reading (patch_pos p O i).1 Real.log (O.index i) (O.index i)

omit [Fintype G] in
theorem patch_shift (A : Matrix G G ℝ) (O : NativeWindowRoster G) (u : ℝ) (i : G) :
    actualLocalGram A O u i = patch A O i + u • (1 : Matrix (O.patch i) (O.patch i) ℝ) := by
  change patch A O i + u • ((1 : Matrix G G ℝ).submatrix (O.embed i) (O.embed i)) = _
  rw [Matrix.submatrix_one _ (O.embed i).injective]

omit [Fintype G] in
theorem diag_read (A : Matrix G G ℝ) (O : NativeWindowRoster G) (u : ℝ) (i : G) :
    actualRtilde A O u i i =
      (patch A O i + u • (1 : Matrix (O.patch i) (O.patch i) ℝ))⁻¹ (O.index i) (O.index i) := by
  rw [actualRtilde,dif_pos (O.center i),patch_shift]
  rfl

def difference (A : Matrix G G ℝ) (O : NativeWindowRoster G) (i : G) (u : ℝ) :=
  (A+u • (1 : Matrix G G ℝ))⁻¹ i i - actualRtilde A O u i i

theorem local_integral (p : A.PosDef) (O : NativeWindowRoster G) (i : G) :
    IntegrableOn (difference A O i) (Ioi 0) ∧
    (∫ u in Ioi 0, difference A O i u) = localLog p O i - reading p.1 Real.log i i := by
  have a := integral (patch_pos p O i) (O.index i) (O.index i)
  have b := integral p i i
  have e : difference A O i = fun u => integrand (patch A O i) (O.index i) (O.index i) u -
      integrand A i i u := by
    funext u
    simp only [integrand,difference,diag_read,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      if_true,smul_eq_mul,mul_one]
    ring
  rw [e]
  exact ⟨a.1.sub b.1,by rw [integral_sub a.1 b.1,a.2,b.2]; rfl⟩

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.patch
#print axioms XuGap.WindowLog.patch_pos
#print axioms XuGap.WindowLog.localLog
#print axioms XuGap.WindowLog.patch_shift
#print axioms XuGap.WindowLog.diag_read
#print axioms XuGap.WindowLog.difference
#print axioms XuGap.WindowLog.local_integral
