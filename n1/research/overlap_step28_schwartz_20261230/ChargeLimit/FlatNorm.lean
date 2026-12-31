import ChargeLimit.FlatOrders

/-! The averaged norms have the volume normalization R^(-3).
The opposite order is reflected in both time and space. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

lemma Average.scaled (b : Average ψ) (hR : 0 < R) :
    Continuous (spread ψ R) ∧ HasCompactSupport (spread ψ R) := by
  obtain ⟨hc,hk⟩ := window_data b.smooth.continuous b.compact hR
  exact ⟨continuous_const.mul hc,hk.mul_left (f:=fun _ => (R^3)⁻¹)⟩

lemma spread_corr (ψ : Profile) (hR : 0 < R) (z : Space) :
    R^3 * corr (spread ψ R) z = scale (corr ψ) R z := by
  have he : corr (spread ψ R) z = (R^3)⁻¹*(R^3)⁻¹ * corr (scale ψ R) z := by
    rw [corr,corr,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [spread]
    ring
  rw [he,corr_scale ψ hR]
  field_simp

lemma spread_pair (b : Average ψ) (hR : 0 < R) (hj : Continuous (j t)) :
    R^3 * pair (spread ψ R) j t = panel (corr ψ) j R t := by
  obtain ⟨hc,hk⟩ := b.scaled hR
  rw [pair_corr hc hk hj,panel,VacuumSign.read,VacuumSign.read,← integral_const_mul]
  simp only [← mul_assoc,spread_corr ψ hR]

lemma reverse_panel (ψ : Profile) (R t : ℝ) (G : Current) :
    panel (corr ψ) (reverseOrder G) R t = -panel (corr ψ) G R (-t) := by
  unfold panel VacuumSign.read reverseOrder
  rw [← integral_neg_eq_self (fun z => scale (corr ψ) R z * -G (-t) (-z)) volume]
  simp only [scale,smul_neg,corr_even,neg_neg,mul_neg,integral_neg]

theorem TwoSided.sum_pair (d : TwoSided G K m ρ C D) (b : Average ψ) (hR : 0 < R)
    (ht : 0 < t) :
    R^3 * (pair (spread ψ R) G t + pair (spread ψ R) (reverseOrder G) t) =
      panel (corr ψ) (bothOrders G) R t := by
  have hf := d.forward.slice ht
  have hg : Continuous (G (-t)) := d.backward.slice ht
  have hv : Continuous (reverseOrder G t) := (hg.comp continuous_neg).neg
  have hw := window_data b.corr.1 b.corr.2 hR
  have hu := test_integrable (j:=G) hw hf
  have hx := test_integrable (j:=G) hw hg
  rw [mul_add,spread_pair b hR hf,spread_pair b hR hv,reverse_panel,← sub_eq_add_neg]
  unfold panel VacuumSign.read bothOrders
  simp only [mul_sub,integral_sub hu hx]

end ChargeLimit.Flat
