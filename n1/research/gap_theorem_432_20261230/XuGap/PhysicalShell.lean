import XuGap.CenterDistance
import XuGap.PhysicalQuadratic

/-!
# Physical translates have the required spectral transfer

Replace both shifts of the finite-wave witness by the common shell
action. The covariance check uses only actual compressed operators.
-/

noncomputable section

open MeasureTheory Real Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : ℝ → H →L[ℂ] H} {Ω : H} {T : ShellTranslations P Ω} {S : JointSpectrum H}

theorem ShellTranslations.agrees.covariant (w : T.agrees S) {e : ℝ}
    (he : 0 < e) (hu : e ≤ 1/8) {A : H →L[ℂ] H} (h : compressed (S.cut e) A = A)
    (x y : Momentum) : T.shift e x (T.shift e y A) = T.shift e (x+y) A := by
  have h' : compressed (S.cut e) (S.transport y A) = S.transport y A := by
    rw [← S.transport_cut,h]
  rw [w e he hu _ h,w e he hu _ h',w e he hu _ h,S.transport_add]

-- Unfold OuterBands and Carries here to keep this result independent of completeness.
theorem ShellTranslations.agrees.outer (w : T.agrees S) {A : ℝ → H →L[ℂ] H}
    (h : ∀ e, 0 < e → e ≤ 1/8 → compressed (S.cut e) (A e) = A e) :
    (∀ E, 0 < E → E ≤ 1/8 → RegularBand (fun x => T.shift E x (A E)) ∧
      ∃ U : TransferBand E (fun x => T.shift E x (A E)), U.shift = T.shift E) ∧
    ∀ E, 0 < E → E ≤ 1/8 → T.shift E 0 (A E) = A E := by
  constructor
  · intro e he hu
    have hr : Nonempty (TransferBand e (fun x => T.shift e x (A e))) := by
      have heq : S.moving (A e) e 1 = fun x => T.shift e x (A e) := by
        funext x
        rw [JointSpectrum.moving,one_smul,h e he hu,w e he hu _ (h e he hu)]
      have ht := S.transfers (A e) he.le zero_le_one
      rwa [one_mul,heq] at ht
    obtain ⟨u⟩ := hr
    let V : TransferBand e (fun x => T.shift e x (A e)) :=
      { u with
        shift := T.shift e
        norm := T.norm e
        cov := w.covariant he hu (h e he hu) }
    exact ⟨T.regular _ _,V,rfl⟩
  · intro e he hu
    rw [w e he hu _ (h e he hu),S.transport_zero]

variable [CompleteSpace H]
variable {L ι : Type} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
  (i : TripleIndex → ι)

theorem ContinuumSector.physical_outer (w : T.agrees S) (p : TripleIndex) :
    OuterBands T (X.tensorFamily i p) :=
  w.outer fun e _ _ => X.tensor_supported i p e

theorem ContinuumSector.split_of_tail (w : T.agrees S)
    {C : ℝ} (h : ∀ p e, 0 < e → e ≤ 1/8 → ∀ n : ℕ,
      ‖T.innerCut (X.tensorFamily i p) e n‖ ≤ C * e^5 * (1/2:ℝ)^(3*n)) :
    X.transferSplit i (1/8) := by
  let K := 8*π*centerMoment
  refine ⟨max C K,?_⟩
  intro e he hu n
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  intro p _
  let A := X.tensorFamily i p e
  let B := T.innerCut (X.tensorFamily i p) e n
  have ha : ‖A‖ ≤ ‖B‖ + ‖A-B‖ := by
    simpa only [show B+(A-B) = A by abel] using norm_add_le B (A-B)
  refine (ha.trans (add_le_add (h p e he hu n) (X.high_transfer i T w p he hu n))).trans ?_
  have hg := magnitude_nonneg (X.tensorGrad i) e
  rw [mul_add,mul_assoc C]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg (mul_nonneg (by positivity) hg) he.le))

end XuGap
