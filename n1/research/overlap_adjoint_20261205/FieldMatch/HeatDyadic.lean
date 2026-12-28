import HeatWeight
import XuGap.SeparatedBound

/-!
# Reconstruction of the doubly weighted form by a norm-converging dyadic sequence
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {R : ℝ → ℝ → H →L[ℂ] H} {B t : ℝ} {b : ℕ}

def heatSequence (S : JointSpectrum H) (R : ℝ → ℝ → H →L[ℂ] H) (b : ℕ) (t : ℝ) (j : ℕ) :=
  heatDamp S (b+1) * R t (2^j) * heatDamp S (b+1)

omit [CompleteSpace H] in
theorem heat_increment (hc : heatCompatible S R) (ht : 0 ≤ t)
    (h : ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ B * K^b) (j : ℕ) :
    dist (heatSequence S R b t j) (heatSequence S R b t (j+1)) ≤
      (2 * B * 2^b) * (1/2)^j := by
  have a : 0 < (2:ℝ)^j := by positivity
  have k : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  rw [dist_comm,dist_eq_norm,heatSequence,heatSequence,← hc t ht _ _ a k]
  refine (heat_damp_step S (b+1) a _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h _ (one_le_pow₀ (by norm_num))) (by positivity)).trans_eq ?_
  rw [pow_succ (2:ℝ) j,pow_succ (2^j : ℝ) b,mul_pow,one_div,inv_pow]
  field_simp
  ring

omit [CompleteSpace H] in
theorem heat_cut_limit (hc : heatCompatible S R) (ht : 0 ≤ t)
    {Y : H →L[ℂ] H} (hy : Tendsto (heatSequence S R b t) atTop (𝓝 Y))
    {d : ℝ} (hd : 0 < d) :
    S.cut d * Y * S.cut d = heatDamp S (b+1) * R t d * heatDamp S (b+1) := by
  refine tendsto_nhds_unique ((hy.const_mul (S.cut d)).mul_const (S.cut d))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop d)] with j hj
  change _ = S.cut d * (heatDamp S (b+1) * R t (2^j) * heatDamp S (b+1)) * S.cut d
  rw [← hc t ht d (2^j) hd hj,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    ← heat_weight_comm S (b+1) d]
  simp only [mul_assoc,heat_weight_comm]

theorem heat_weighted (hc : heatCompatible S R) (ht : 0 ≤ t) (hp : 0 ≤ B)
    (h : ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ B * K^b) :
    ∃ Y : H →L[ℂ] H, Tendsto (heatSequence S R b t) atTop (𝓝 Y) ∧
      ‖Y‖ ≤ (1+4*2^b) * B ∧
      ∀ d : ℝ, 0 < d →
        S.cut d * Y * S.cut d = heatDamp S (b+1) * R t d * heatDamp S (b+1) := by
  obtain ⟨Y,hy,k⟩ := dyadic_operator_limit (f := heatSequence S R b t)
    (by positivity : 0 ≤ 2 * B * 2^b) 0 (fun j _ => heat_increment hc ht h j)
  refine ⟨Y,hy,?_,fun _ hd => heat_cut_limit hc ht hy hd⟩
  have k₀ := k 0
  rw [zero_add,dist_comm,dist_eq_norm,pow_zero,mul_one] at k₀
  have u := h 1 le_rfl
  rw [one_pow,mul_one] at u
  have hw := heat_damp_contract S (b+1)
  have s : ‖heatSequence S R b t 0‖ ≤ B := by
    rw [heatSequence,pow_zero]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans u)))
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans k₀)).trans
    ((add_le_add le_rfl s).trans_eq (by ring))

#print axioms XuGap.EnergyUnits.heat_increment
#print axioms XuGap.EnergyUnits.heat_cut_limit
#print axioms XuGap.EnergyUnits.heat_weighted

end EnergyUnits
end XuGap
