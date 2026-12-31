import ChargeLimit.TransportTower

/-! The total size of an arbitrary finite family from bounds on its individual terms. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
lemma aggregate (h : (Fintype.card ι : ℝ) = L^4) (hl : 0 < L) {u : ι → V}
    (hu : ∀ i, ‖u i‖ ≤ C / L^4) : ‖∑ i, u i‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h,mul_div_cancel₀ _ (by positivity)]

lemma scaled (h : (Fintype.card ι : ℝ) = L^4) (hl : 0 < L) {u : ι → V}
    (hu : ∀ i, Real.sqrt L * ‖u i‖ ≤ C / L^4) :
    Real.sqrt L * ‖∑ i, u i‖ ≤ C := by
  have hs := Real.sqrt_nonneg L
  have he (x : V) : ‖(Real.sqrt L:ℂ) • x‖ = Real.sqrt L * ‖x‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  rw [← he,Finset.smul_sum]
  exact aggregate h hl fun i => (he _).trans_le (hu i)

lemma leading (h : (Fintype.card ι : ℝ) = L^4) (hl : 0 < L) (H : ℝ) (x : V) :
    ∑ _ : ι, ((H / L^4 : ℝ):ℂ) • x = (H:ℂ) • x := by
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  congr 1
  norm_cast
  rw [h,mul_div_cancel₀ _ (by positivity)]

end ChargeLimit.Transport
