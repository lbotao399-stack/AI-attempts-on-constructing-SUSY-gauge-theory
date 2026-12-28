import XuGap.RotationColumn

/-!
# Grading selects the odd summands of both rotated columns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (hr : X.action.momentum g = spatialTurn R) (e : GapScale) (f : TimeTest)

variable (u : ShortSeed 1)
theorem ContinuumSector.column_grade (X : ContinuumSector S L ι) (i : ι) :
    X.fields.grade.sign (X.oddColumn e i u.f X.fields.vacuum) =
      if X.fields.parity i then -(X.oddColumn e i u.f X.fields.vacuum)
        else X.oddColumn e i u.f X.fields.vacuum := by
  have hh : X.fields.grade.core X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext X.fields.evenVacuum
  have he : S.lowInput e X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (S.cut_ground X.ground e.property.1.le)
  have h := X.odd_limit e u i X.fields.vacuum
  simp only [he] at h
  have ha := (X.fields.grade.output (X.fields.parity i)).continuous.continuousAt.tendsto.comp h
  have hd := tendsto_nhds_unique (ha.congr' (Eventually.of_forall fun n =>
    (X.fields.odd_even i _ X.fields.vacuum).symm.trans (by rw [hh]))) h
  cases hp : X.fields.parity i <;> simp [hp,Grading.output] at hd ⊢
  · exact hd
  simpa only [neg_neg] using congrArg Neg.neg hd

omit [CompleteSpace H] in
theorem filter_odd_sum {s : Finset ι} {c : ι → ℂ} {b : ι → Bool}
    {v : H} {w : ι → H} {D : H →L[ℂ] H} (hv : D v = -v)
    (hw : ∀ k, D (w k) = if b k then -w k else w k)
    (h : v = ∑ k ∈ s, c k • w k) :
    v = ∑ k ∈ s.filter (fun k => b k), c k • w k := by
  have h₂ : (2:ℂ) • v = (2:ℂ) • ∑ k ∈ s.filter (fun k => b k), c k • w k := by
    rw [two_smul,← sub_neg_eq_add,← hv,h,map_sum,← Finset.sum_sub_distrib,
      Finset.sum_filter,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,hw k]
    cases b k <;> simp [two_smul]
  exact (smul_right_injective H (by norm_num : (2:ℂ) ≠ 0)) h₂

include hr in
theorem ContinuumSector.turn_odd (hi : X.fields.parity i = true) :
    (X.action.motion g).W (X.oddColumn e i u.f X.fields.vacuum) =
      ∑ k ∈ (X.mix g i).support.filter (fun k => X.fields.parity k),
        X.mix g i k • X.oddColumn e k u.f X.fields.vacuum := by
  apply filter_odd_sum _ (fun k => X.column_grade e u k) (ContinuumSector.turn_column hr e u.f i)
  rw [X.gradedMotion,X.column_grade,hi,if_pos rfl,map_neg]

include hr in
theorem ContinuumSector.turn_odd_conjugate (hi : X.fields.parity i = true) :
    (X.action.motion g).W (X.oddColumn e (X.fields.conjugate i) u.f X.fields.vacuum) =
      ∑ k ∈ (X.mix g i).support.filter (fun k => X.fields.parity k),
        conj (X.mix g i k) • X.oddColumn e (X.fields.conjugate k) u.f X.fields.vacuum := by
  refine filter_odd_sum (D := X.fields.grade.sign) ?_ ?_
    (ContinuumSector.turn_conjugate hr e u.f i)
  · rw [X.gradedMotion,X.column_grade,X.fields.same,hi,if_pos rfl,map_neg]
  intro k
  rw [X.column_grade,X.fields.same]

#print axioms XuGap.ContinuumSector.column_grade
#print axioms XuGap.filter_odd_sum
#print axioms XuGap.ContinuumSector.turn_odd
#print axioms XuGap.ContinuumSector.turn_odd_conjugate

end XuGap
