import SignedRows.SeriesIdentity
import GroupedPaths.ChartInverse

/-! The same projection admits a comparison isomorphism. A single weighted defect then suffices even for the perturbed rectangular map. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {α q d : ℝ}
  {l : I → ℝ} {r : J → ℝ} {E : Paths Ω α J J}
  (h : weighted E.price r r q) (lt : q < 1)

theorem projected_transfer (P : Matrix I I ℂ) (A B : Matrix J I ℂ) (C R : Matrix I J ℂ)
    (zero : R*B = P) (ran : P*C = C) (act : A*P = A) (surj : A*C = 1) :
    C*A = P := by
  have eq : (A*R)*(B*C) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A R B,zero,act,surj]
  have rev := mul_eq_one_comm.mp eq
  calc
    _ = R*((B*C)*(A*R))*B := by
      rw [← Matrix.mul_assoc R (B*C),← Matrix.mul_assoc R B C,zero,ran,
        Matrix.mul_assoc C (A*R) B,Matrix.mul_assoc A R B,zero,act]
    _ = P := by rw [rev,Matrix.mul_one,zero]

variable {P : Ω → Matrix I I ℂ} {A B : Ω → Matrix J I ℂ}
    {D R : Ω → Matrix I J ℂ} {W : Paths Ω α I J}

theorem series_resolves (ha : 0 ≤ α)
    (cmp : Resolves P B R) (act : ∀ x, A x * P x = A x)
    (w : ∀ x, W.read x = P x * D x) (e : ∀ x, E.read x = 1 - A x * D x) :
    Resolves P A (W.mul (seriesPaths h lt)).read := by
  have idp (x : Ω) : P x * P x = P x := by
    conv_lhs => rhs; rw [← cmp.left x]
    rw [← Matrix.mul_assoc,cmp.ran,cmp.left]
  have k (x : Ω) : P x * (W.mul (seriesPaths h lt)).read x = (W.mul (seriesPaths h lt)).read x ∧
      A x * (W.mul (seriesPaths h lt)).read x = 1 := by
    rw [Paths.mul_read _ _ ha,w]
    apply projected_resolves _ _ _ (idp x) (act x)
    rw [← e]
    exact series_right h lt ha x
  exact ⟨fun x => (k x).1,fun x => projected_transfer _ _ _ _ _ (cmp.left x)
    (k x).1 (act x) (k x).2,fun x => (k x).2⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.projected_transfer
#print axioms XuGap.SignedRows.series_resolves
