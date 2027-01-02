import SignedRows.RestoredEnds

/-! One physical comparison on the same projected source and one weighted right defect give the full two-directional transfer. No small unweighted matrix sum is assumed. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths Matrix
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}

variable {X : Paths Ω α (F ⊕ G) J} {B : Paths Ω α F F} {AF : Paths Ω α J F}
    {AG : Paths Ω α J G} {t : J → ℝ}

variable {A₀ : Ω → Matrix J (F ⊕ G) ℂ} {D : Ω → Matrix (F ⊕ G) J ℂ}
    {W : Paths Ω α (F ⊕ G) J} {E : Paths Ω α J J} {q : ℝ}

structure weightedDefect (V : Transfer Ω F G J) (T : Ω → Matrix J J ℂ) (t : J → ℝ)
    (R c q : ℝ) (D : Ω → Matrix (F ⊕ G) J ℂ) (W : Paths Ω α (F ⊕ G) J)
    (E : Paths Ω α J J) : Prop where
  seed : ∀ x, W.read x = V.projection x * D x
  error : ∀ x, E.read x = 1 - scaledMap V T R x * D x
  small : q ≤ 1/2
  left : weighted W.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t c
  right : weighted E.price t t q
  seedSquare : relativeBoth W.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (c/R^2)
  errorSquare : relativeRows E.price.transpose t (c/R^2)

theorem scaled_action (R : ℝ) (T : Ω → Matrix J J ℂ)
    (cmp : Resolves V.projection A₀ Q) (x : Ω) :
    scaledMap V T R x * V.projection x = scaledMap V T R x := by
  have idp (x : Ω) : V.projection x * V.projection x = V.projection x := by
    conv_lhs => rhs; rw [← cmp.left x]
    rw [← Matrix.mul_assoc,cmp.ran,cmp.left]
  rw [scaledMap,Transfer.compressed,Matrix.mul_assoc,fine_commute,← Matrix.mul_assoc,
      Matrix.mul_assoc (T x), Matrix.mul_assoc (V.row x),idp]

theorem weighted_transfer (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c)
    (cmp : Resolves V.projection A₀ Q)
    (a : scaledInputs V T t R c B AF AG) (w : weightedDefect V T t R c q D W E) :
    ∃ C, Resolves V.projection V.compressed C ∧
      squareEnds α (2*c^3/R^3) (2*c^3*R^5) (4*c^4) V C := by
  have lt : q < 1 := lt_of_le_of_lt w.small (by norm_num)
  have h := series_resolves w.right lt ha cmp (scaled_action R T cmp) w.seed w.error
  obtain ⟨hs,hc⟩ := series_cap w.right lt w.small dc w.left w.seedSquare w.errorSquare
  exact ⟨_,restore_resolves p h,restored_ends ha p dc h a hs hc⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weightedDefect
#print axioms XuGap.SignedRows.scaled_action
#print axioms XuGap.SignedRows.weighted_transfer
