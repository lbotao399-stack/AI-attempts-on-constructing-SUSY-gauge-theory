import XuGap.DampLift

/-!
# The norm limit is the unique kernel of the coherent energy family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {K : ℝ} {D : ℝ → H →L[ℂ] H}
    (h : CoherentSlice S physicalUnit D) (u : SliceGrowth D m K)

include h in
theorem CoherentSlice.damped_recovery (k : ℕ) {A : H →L[ℂ] H}
    (ht : Tendsto (S.dampedCut k D) atTop (𝓝 A)) (hc : 0 < c) :
    S.restore k A c = D c := by
  apply tendsto_nhds_unique (((S.restoreAt k c).continuous.tendsto _).comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
  have e := h hc (hn.trans (le_add_of_nonneg_left zero_le_one))
  simp only [physicalUnit,mul_one] at e
  change D c = S.restore k (S.lower k (D (1+(n:ℝ)))) c
  rw [S.restore_lower _ _ hc,e]

include h u in
theorem SliceGrowth.realize [CompleteSpace H] :
    ∃ A, Tendsto (S.dampedCut (m+2) D) atTop (𝓝 A) ∧
      (∀ c, 0 < c → S.restore (m+2) A c = D c) ∧
      ‖A‖ ≤ K + ∑' i, dampBill K m i := by
  obtain ⟨A,e⟩ := u.damped_exists h
  exact ⟨A,e,fun _ hc => h.damped_recovery _ e hc,
    le_of_tendsto e.norm (Eventually.of_forall (u.damped_cost h))⟩

#print axioms XuGap.CoherentSlice.damped_recovery
#print axioms XuGap.SliceGrowth.realize

end XuGap
