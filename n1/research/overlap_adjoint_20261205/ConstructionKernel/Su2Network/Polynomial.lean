import Su2Network.Remainder

/-! The polynomial is evaluated with the actual derivatives. Its scalar remainder is bounded before summing over roots. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ} {k : ℕ}

/-- The degree-k polynomial formed from the actual derivatives at the chart center. -/
def homogeneous (F : Chart n → ℂ) (k : ℕ) (u : Chart n) : ℂ :=
  (∑ v : Fin k → Label n, vertex F v * ∏ i, u (v i)) / k.factorial

theorem permute_value (E : Expansion d F b c) (u : Chart n) (σ : Equiv.Perm (Fin k)) :
    (∑ v : Fin k → Label n, coefficient E ⟨k,v ∘ σ⟩ * ∏ i, u (v i)) =
      power E k (fun _ => u) := by
  rw [power_apply]
  refine Eq.trans ?_ (Equiv.sum_comp (permute (n:=n) σ)
    (fun v => coefficient E ⟨k,v⟩ * ∏ i, u (v i)))
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (coefficient E ⟨k,v ∘ σ⟩ * ·) (Equiv.prod_comp σ (u ∘ v)).symm

theorem homogeneous_eq (E : Expansion d F b c) (k : ℕ) (u : Chart n) :
    homogeneous F k u = power E k (fun _ => u) := by
  have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold homogeneous
  simp_rw [vertex_permutations E,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [permute_value E]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn]

theorem homogeneous_sum (E : Expansion d F b c) {u : Chart n} (hu : Inside d.radius u) :
    HasSum (fun k => homogeneous F k u) (F u) := by
  simp_rw [homogeneous_eq E]
  exact power_eval E hu

theorem homogeneous_value (E : Expansion d F b c) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {u : Chart n} (hu : Inside t u) :
    ‖homogeneous F k u‖ ≤ ‖power E k‖ * t^k := by
  rw [homogeneous_eq E]
  apply ((power E k).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin k => ‖u‖)
    (g:=fun _ => t) (fun _ _ => norm_nonneg _) (fun _ _ => (pi_norm_le_iff_of_nonneg ht).mpr hu)

theorem value_error (E : Expansion d F b c) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hs : t ≤ d.radius) {u : Chart n} (hu : Inside t u) :
    ‖F u - ∑ j ∈ Finset.range k, homogeneous F j u‖ ≤ b * (t/d.radius)^k := by
  have hh := (hasSum_nat_add_iff' k).mpr
    (homogeneous_sum E (u:=u) (fun i => (hu i).trans hs))
  obtain ⟨ha,hb⟩ := series_tail (fun j => norm_nonneg (power E j)) d.radius_pos ht hs
    (power_price E).1 (power_price E).2 k
  exact (hh.norm_le_of_bounded ha.hasSum (fun j => homogeneous_value E (j+k) ht hu)).trans hb

end XuGap.Su2Construction.Network
end
