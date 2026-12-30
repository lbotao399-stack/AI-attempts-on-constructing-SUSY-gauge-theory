import SignedRows.SourceFactors

/-! The recovered inverse solves the original rectangular equations. The target factor needs no independent inverse hypothesis. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths Matrix
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}

def scaledMap (V : Transfer Ω F G J) (T : Ω → Matrix J J ℂ) (R : ℝ) (x : Ω) :=
  T x * V.compressed x * fineFactor F G R

def restored (T : Ω → Matrix J J ℂ) (R : ℝ) (Q : Ω → Matrix (F ⊕ G) J ℂ) (x : Ω) :=
  fineFactor F G R * Q x * T x

theorem restore_resolves (p : 0 < R) (h : Resolves V.projection (scaledMap V T R) Q) :
    Resolves V.projection V.compressed (restored T R Q) := by
  constructor
  · intro x
    rw [restored,← Matrix.mul_assoc,← Matrix.mul_assoc,← fine_commute,
      Matrix.mul_assoc (fineFactor F G R) (V.projection x) (Q x), h.ran]
  · intro x
    have e := h.left x
    rw [scaledMap] at e
    have a : restored T R Q x * V.compressed x * fineFactor F G R =
        V.projection x * fineFactor F G R := by
      rw [restored,← fine_commute]
      simp only [Matrix.mul_assoc] at e ⊢
      rw [e]
    have b := congrArg (fun M => M * fineFactor F G R⁻¹) a
    simp only [Matrix.mul_assoc,fine_inverse p,Matrix.mul_one] at b
    simpa only [Matrix.mul_assoc] using b
  · intro x
    have e := h.right x
    rw [scaledMap, Matrix.mul_assoc,Matrix.mul_assoc] at e
    rw [restored,Matrix.mul_assoc]
    have g := mul_eq_one_comm.mp e
    simpa only [Matrix.mul_assoc] using g

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.scaledMap
#print axioms XuGap.SignedRows.restored
#print axioms XuGap.SignedRows.restore_resolves
