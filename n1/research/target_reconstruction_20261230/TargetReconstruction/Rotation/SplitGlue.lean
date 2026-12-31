import TargetReconstruction.Rotation.SplitFrame

/-! Comparing the limiting constants on intersecting half spaces. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


structure Estimate (H F : Space → ℂ) (E : ℝ → ℝ) (R : ℝ) (i : Ix) (s : ℝ) (c : ℂ) : Prop where
  bound : ∃ B, ∀ t : ℝ, R ≤ t → ‖F ((-(s*t)) • axis i)‖ ≤ B
  main : ∀ p : Space, R ≤ s * p i →
    ‖H p - c‖^2 ≤ 4 * E (s * p i) * ‖F ((-(p i)) • axis i)‖

variable {H F : Space → ℂ} {E : ℝ → ℝ} {R : ℝ} {i j : Ix} {s r : ℝ} {c b : ℂ}

private lemma along (e : Estimate H F E R i s c) (he : Tendsto E atTop (𝓝 0))
    (hn : ∀ t, 0 ≤ E t) (hs : s = 1 ∨ s = -1)
    (p : ℝ → Space) (hp : ∀ t, p t i = s*t) : Tendsto (fun t => H (p t)) atTop (𝓝 c) := by
  obtain ⟨B,hB⟩ := e.bound
  have h : Tendsto (fun t => 4 * E t * B) atTop (𝓝 0) := by
    simpa using (he.const_mul 4).mul_const B
  have a : Tendsto (fun t => ‖H (p t) - c‖^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h
    filter_upwards [eventually_ge_atTop R] with t ht
    have u : s * p t i = t := by rw [hp,← mul_assoc,← sq,sq_eq_one_iff.mpr hs,one_mul]
    have g := e.main (p t) (u.symm ▸ ht)
    rw [u,hp] at g
    exact g.trans (mul_le_mul_of_nonneg_left (hB t ht) (mul_nonneg (by norm_num) (hn _)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using a.sqrt

private lemma agree (e : Estimate H F E R i s c) (f : Estimate H F E R j r b)
    (he : Tendsto E atTop (𝓝 0)) (hn : ∀ t, 0 ≤ E t)
    (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) (h : i ≠ j) : c = b := by
  let p := fun t : ℝ => (WithLp.toLp 2 fun k : Ix => if k = i then s*t else r*t : Space)
  exact tendsto_nhds_unique (along e he hn hs p (by simp [p])) (along f he hn hr p (by simp [p,h.symm]))

lemma glue (he : Tendsto E atTop (𝓝 0)) (hn : ∀ t, 0 ≤ E t)
    (h : ∀ i s, s = 1 ∨ s = -1 → ∃ c, Estimate H F E R i s c) :
    ∃ c, ∀ (p : Space) (i : Ix), R ≤ |p i| →
      ‖H p - c‖^2 ≤ 4 * E |p i| * ‖F ((-(p i)) • axis i)‖ := by
  obtain ⟨c,hc⟩ := h 0 1 (Or.inl rfl)
  obtain ⟨b,hb⟩ := h 1 1 (Or.inl rfl)
  refine ⟨c,fun p i hp => ?_⟩
  obtain ⟨s,hs,e⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * p i = |p i| := by
    rcases le_total 0 (p i) with a|a
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg a]⟩
    · exact ⟨-1,Or.inr rfl,by simp [abs_of_nonpos a]⟩
  obtain ⟨a,ha⟩ := h i s hs
  have ac : a = c := by
    by_cases u : i = 0
    · subst i
      exact (agree ha hb he hn hs (Or.inl rfl) (by decide)).trans
        (agree hb hc he hn (Or.inl rfl) (Or.inl rfl) (by decide))
    · exact agree ha hc he hn hs (Or.inl rfl) u
  rw [← ac,← e]
  exact ha.main p (by rwa [e])

end
end TargetReconstruction.Rotation.Split
