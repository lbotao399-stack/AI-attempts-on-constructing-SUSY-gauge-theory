import XuGap.ClusterOperator

/-!
# Exact all-energy realization from a cofinal set of compressed tests

One bound at the positive integer energy cutoffs gives an operator
at the same damping order and with the same constant. Coherence
identifies every real compression of that operator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {A : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

omit [CompleteSpace H] in
theorem CoherentSlice.radial (a : CoherentSlice J physicalUnit A)
    (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, J.restore m (J.dampedCut m A n) c = A c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
  have e := a hc (hn.trans (le_add_of_nonneg_left zero_le_one))
  simpa only [JointSpectrum.dampedCut,J.restore_lower _ _ hc,physicalUnit,mul_one] using e

theorem CoherentSlice.kernel_iff (a : CoherentSlice J physicalUnit A) :
    (∀ n, ‖J.dampedCut m A n‖ ≤ C) ↔
    ∃ D : H →L[ℂ] H, ‖D‖ ≤ C ∧ ∀ c, 0 < c → J.restore m D c = A c := by
  constructor
  · intro h
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have hc := (norm_nonneg _).trans (h 0)
    refine ⟨clusterOperator U _ h hc,clusterOperator_bound _ _ _ _,fun c hp => ?_⟩
    rw [J.restore_eq]
    apply clusterOperator_exact
    exact (a.radial m c hp).filter_mono (Ultrafilter.of_le _)
  rintro ⟨D,h,e⟩ n
  have hn : 0 < 1+(n:ℝ) := by positivity
  rw [JointSpectrum.dampedCut,← e _ hn,J.lower_restore _ _ hn]
  exact (compress_contracts _ _ (J.cut_band _).contraction).trans h

#print axioms XuGap.CoherentSlice.radial
#print axioms XuGap.CoherentSlice.kernel_iff

end XuGap
