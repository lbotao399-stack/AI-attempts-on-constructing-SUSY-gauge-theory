import D4Bridge.NumericalPair
import D4Bridge.FullDifference

/-! Diagonal limits on finite linear combinations of exterior words control every two-sided spectral corner. The radius of the finite approximation may depend on the vector. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {U : ℝ → H →L[ℂ] H} {f : H → H → ℕ → ℂ} {m : ℕ} {b : ℝ}

omit [CompleteSpace H] in
theorem heat_pre_entry {A : H →L[ℂ] H} (h : CoherentSlice J physicalUnit U)
    (lim : ∀ u v : H, Tendsto (fun n : ℕ => ⟪J.buffer u,U n (J.buffer v)⟫_ℂ)
      atTop (𝓝 ⟪u,A v⟫_ℂ)) (m : ℕ) (e : ℝ) (he : 0 < e) (u v : H) :
    ⟪heatPreimage J m e u,A (heatPreimage J m e v)⟫_ℂ =
      ⟪u,J.lower m (U e) v⟫_ℂ := by
  apply tendsto_nhds_unique (lim _ _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop e)] with n hn
  have ha : compressed (J.cut e) (U n) = U e := by
    simpa only [physicalUnit,mul_one] using h he hn
  rw [heat_cut,heat_cut,(J.cut_band e).hermitian,← ha]
  exact (damp_inner J m u (compressed (J.cut e) (U n) (J.damp m v))).symm

def diagonalAt (Z : ContinuumSector J Λ ι) (m : ℕ) (b : ℝ) (f : H → H → ℕ → ℂ) : Prop :=
  ∀ u ∈ exteriorSpan Z, ∃ z : ℂ, Tendsto (f u u) atTop (𝓝 z) ∧
    ‖z‖ ≤ b * ‖weightedBuffer J m u‖ ^ 2

theorem diagonal_cut (h : bufferReading J U f) (hb : 0 ≤ b)
    (test : diagonalAt Z m b f) {e : ℝ} (he : 0 < e) : ‖J.lower m (U e)‖ ≤ 2 * b := by
  obtain ⟨coh,A,hA⟩ := h
  have closed : IsClosed {u : H | ‖⟪u,A u⟫_ℂ‖ ≤ b * ‖weightedBuffer J m u‖ ^ 2} :=
    isClosed_le (continuous_id.inner A.continuous).norm
      (continuous_const.mul ((weightedBuffer J m).continuous.norm.pow 2))
  have sub : exteriorSpan Z ⊆ {u : H | ‖⟪u,A u⟫_ℂ‖ ≤ b * ‖weightedBuffer J m u‖ ^ 2} := by
    intro u hu
    obtain ⟨z,hz,hb⟩ := test u hu
    rw [tendsto_nhds_unique hz (hA u u).1] at hb
    exact hb
  apply numerical_operator _ hb
  intro x
  have hv : ‖⟪heatPreimage J m e x,A (heatPreimage J m e x)⟫_ℂ‖ ≤
      b * ‖weightedBuffer J m (heatPreimage J m e x)‖ ^ 2 :=
    closure_minimal sub closed (exterior_dense Z _)
  rw [heat_pre_entry coh (fun u v => (hA u v).2) _ _ he,weighted_cut] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((J.cut_band e).apply x) 2) hb)

#print axioms XuGap.NativeSchwartz.heat_pre_entry
#print axioms XuGap.NativeSchwartz.diagonalAt
#print axioms XuGap.NativeSchwartz.diagonal_cut
end XuGap.NativeSchwartz
