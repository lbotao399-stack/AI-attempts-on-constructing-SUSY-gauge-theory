import XuGap.ColumnVacuum
import XuGap.GraphSum

/-!
# Uniform short columns from scaled field data, Xu D.3

The input on each compact translate is the graph of the given real
smear and its exact action on the first input band. All shifts,
coefficients and preliminary tests are fixed before taking the limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {F : Filter ι} {Ω : H} {P X : ι → H →L[ℂ] H}
  {Λ : ι → ℝ → LocalTests H} {D : Submodule ℂ H} {r η δ : ℝ}

def LocalTranslates (d : Dense (D : Set H)) (P : H →L[ℂ] H) (Ω : H)
    (Λ : LocalTests H) (r : ℝ) (U : ℝ → H →L[ℂ] H) : Prop :=
  ∀ t : ShortShift r, ∃ A : CoreField D, (A.closure d).Affiliated Λ ∧
    (∀ v, (A.closure d).Rel (P v) (U t.val v)) ∧ (A.closure d).Dual Ω (U t.val Ω)

theorem LocalTranslates.combine {d : Dense (D : Set H)} {p : H →L[ℂ] H} {l : LocalTests H}
    {U : ℝ → H →L[ℂ] H} (h : LocalTranslates d p Ω l r U)
    (c : ShortShift r →₀ ℂ) :
    ∃ B : CompactColumn p Ω l, B.B = shortSum c U ∧
      B.z = ∑ t ∈ c.support, star (c t) • U t.val Ω := by
  choose A ha hb hz using h
  let a (t : ShortShift r) : CompactColumn p Ω l :=
    ⟨(A t).closure d,ha t,U t.val,U t.val Ω,hb t,hz t⟩
  have hD : AdjointCore D (fun t => (a t).graph) :=
    fun t x => ⟨_,(A t).closure_back d x⟩
  exact ⟨columnSum c.support c a d hD,rfl,rfl⟩

omit [CompleteSpace H] in
theorem column_error {p B W Y : H →L[ℂ] H} {K δ : ℝ} (hp : OrthogonalBand p)
    (hY : ‖Y - p * W‖ ≤ δ/2) (hB : ‖W - B‖ < δ/2)
    (hW : ‖W‖ ≤ K) (hd : δ ≤ 1) :
    ‖Y - p.comp B‖ ≤ δ ∧ ‖B‖ ≤ K+1 := by
  have h : ‖p * W - p * B‖ ≤ δ/2 := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.contraction).trans
      hB.le)
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub Y (p * W) (p * B)).trans (by linarith), ?_⟩
  have he := sub_le_iff_le_add.mp (norm_sub_norm_le B W)
  rw [norm_sub_rev] at he
  linarith

variable {E : ι → EnergyPieces D H} {m : ℕ} {C : ℝ}
  {S T : ∀ i, TimeField (E i) m C} {f : TimeTest} {d : Dense (D : Set H)}

theorem short_lift (hc : 0 ≤ C) (hp : ∀ᶠ i in F, OrthogonalBand (P i))
    (h : ∀ i, TimeAverageOf (S i) (T i) f)
    (hs : ∀ i, (S i).Spectral) (hb : ∀ i, (S i).OutputBand (P i))
    (hv : FixedVacuumBound T Ω F)
    (hr : 0 < r) (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 2*C*timeMoment f ≤ δ/4)
    (hx : ∀ i, ‖X i - (T i).block 0 0 0‖ ≤ δ/4)
    (hl : ∀ᶠ i in F, LocalTranslates d (P i) Ω (Λ i η) r ((prepareOrbit h hc).full i)) :
    ∃ c : ShortShift r →₀ ℂ, ∀ σ : ℝ, 0 < σ → ∀ᶠ i in F,
      ∃ a : CompactColumn (P i) Ω (Λ i η),
        a.B = shortSum c ((prepareOrbit h hc).full i) ∧
        ‖(S i).lowWindow - a.B‖ < δ/2 ∧ ‖X i - (P i).comp a.B‖ ≤ δ ∧
        ‖a.B‖ ≤ windowCost m C + 1 ∧ ‖a.z‖ ≤ σ := by
  obtain ⟨c,hc'⟩ := short_window h hc hs hr (half_pos hd)
  refine ⟨c,fun σ hσ => ?_⟩
  have hz := finite_vacuum c (z := fun i t => (prepareOrbit h hc).full i t.val Ω)
    (fun t => smoothed_vacuum h hc hv t.val)
  filter_upwards [hp,hl, (Metric.tendsto_nhds.mp hz σ hσ)] with i pi li zi
  obtain ⟨a,ha,hz'⟩ := li.combine c
  rw [dist_zero_right] at zi
  have e : ‖(S i).lowWindow - a.B‖ < δ/2 := by rw [ha]; exact hc' i
  have hy : ‖X i - P i * (S i).lowWindow‖ ≤ δ/2 := by
    rw [TimeField.window_unit (hs i) (hb i)]
    have hj : ‖(T i).block 0 0 0 - (S i).block 0 0 0‖ ≤ 2*C*timeMoment f := by
      rw [norm_sub_rev]
      simpa using (h i).block_difference 0 0 0
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((T i).block 0 0 0) _).trans
      (by linarith [hx i])
  obtain ⟨hX,hB⟩ := column_error pi hy e (S i).window_bound hd'
  exact ⟨a,ha,e,hX,hB,by rw [hz']; exact zi.le⟩

#print axioms XuGap.LocalTranslates.combine
#print axioms XuGap.column_error
#print axioms XuGap.short_lift

end XuGap
