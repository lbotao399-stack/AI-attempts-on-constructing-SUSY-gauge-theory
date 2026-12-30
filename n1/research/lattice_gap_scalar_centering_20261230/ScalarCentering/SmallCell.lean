import ScalarCentering.Uniform

namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {X : Box} {N s : ℕ} {R : Levels X N E G}
    {f : Point → E} {C ε W H M γ K : ℝ}

/-- The five-derivative estimate in the vacuum note. The factor from the
two powers of the initial mesh cancels in the tail. -/
theorem smooth_marks (hR : Priced R C ε) (hC : 0 ≤ C) (hs : s ≤ N)
    (hW : 0 ≤ W) (hl : Localized X.side W f) (hv : ∀ x, ‖f x‖ ≤ H)
    (hp : OnTorus X.side f) (hM : 0 ≤ M) (hε : ε < 19/10)
    (prof : ∀ i, ∃ J : PureJet X.side 5 f i,
      Localized X.side W (J.J 5) ∧ ∀ u, ‖J.J 5 u‖ ≤ M) (lead : G) :
    ‖kept R f s lead - translated R f lead‖ ≤
      headCost X.L X.h C ε W H s +
      8 * C * (W+1)^4 * M * pace X.L (ε - 19/10) s / (1 - (X.L : ℝ) ^ (ε - 19/10)) := by
  apply (uniform_difference hR hC hs hW hl hv hp (by positivity)
    (five_envelope hW hM prof) (by linarith) lead).trans
  have hh := X.hpos
  unfold tailCost majorant
  rw [show (1/10 + ε - 2 : ℝ) = ε - 19/10 by ring,
    show 2 * C * (4 * (W+1)^4 * M * X.h^2) / X.h^2 = 8 * C * (W+1)^4 * M by
      field_simp
      ring]

/-- A smaller regularity requirement, still uniform over all cutoffs. -/
theorem holder_marks (hR : Priced R C ε) (hC : 0 ≤ C) (hs : s ≤ N)
    (hW : 0 ≤ W) (hl : Localized X.side W f) (hv : ∀ x, ‖f x‖ ≤ H)
    (hp : OnTorus X.side f) (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hgap : 1/10 + ε < γ)
    (prof : ThirdHolder X W M γ f) (lead : G) :
    ‖kept R f s lead - translated R f lead‖ ≤
      headCost X.L X.h C ε W H s +
      tailCost X.L X.h C ε γ (8 * (W+1)^4 * M * X.h^γ) s := by
  have hh := X.hpos
  exact uniform_difference hR hC hs hW hl hv hp (by positivity)
    (holder_envelope hW hM hγ prof) hgap lead

/-- Also compare with the mark using the entire unaveraged subtraction. -/
theorem full_subtraction (hR : Priced R C ε) (hC : 0 ≤ C) (hs : s ≤ N)
    (hW : 0 ≤ W) (hl : Localized X.side W f) (hv : ∀ x, ‖f x‖ ≤ H)
    (hp : OnTorus X.side f) (hK : 0 ≤ K) (he : Envelope X f K γ)
    (hγ : 1/10 + ε < γ) (lead : G) :
    ‖kept R f s lead - kept R f 0 lead‖ ≤
      headCost X.L X.h C ε W H s + tailCost X.L X.h C ε γ K s +
      tailCost X.L X.h C ε γ K 0 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (translated R f lead) _).trans
  apply add_le_add (uniform_difference hR hC hs hW hl hv hp hK he hγ lead)
  rw [norm_sub_rev]
  simpa [headCost] using
    uniform_difference hR hC (Nat.zero_le _) hW hl hv hp hK he hγ lead

end ScalarCentering

#print axioms ScalarCentering.smooth_marks
#print axioms ScalarCentering.holder_marks
#print axioms ScalarCentering.full_subtraction
