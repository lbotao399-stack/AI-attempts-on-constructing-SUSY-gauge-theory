import ChargeLimit.DeficitSign

/-! Uniform integrability from one exponential moment. The
exceptional sets of displacement parameters can vary with the box. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}
variable {A : ℕ → ℕ → ℝ → Prop} {η K M : ℝ}
namespace Deficit
variable (h : Deficit B A η K M)
include h

lemma integrate (i l : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ x ∈ Ioc a b, A i l x →
      (B i l).minus x ≤ c * (1 + (B i l).price η x ^ 2)) :
    (B i l).negative ≤ c * (max (b-a) 0 + M) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have he := integral_mono_ae (B i l).minus_integrable
    (show Integrable (fun x => c * (1 + (B i l).price η x ^ 2)) (volume.restrict (Ioc a b)) from
      (hi.add (h.integrable i l)).const_mul c)
  have hb := he (by
    filter_upwards [h.accepted i l,ae_restrict_mem measurableSet_Ioc] with x ha hx
    exact hu x hx ha)
  rw [integral_const_mul,integral_add hi (h.integrable i l),integral_const,smul_eq_mul,
    mul_one,Measure.real,Measure.restrict_apply_univ] at hb
  change (B i l).negative ≤ c * (volume.real (Ioc a b) + _) at hb
  rw [Real.volume_real_Ioc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right (h.moment i l) _) hc)

lemma bounded : ∃ C, ∀ i l, (B i l).negative ≤ C := by
  refine ⟨_,fun i l => h.integrate i l h.cost.le ?_⟩
  intro x hx ha
  have he := h.energy i l x hx ha
  have hp : (B i l).price η x ≤ 1 + (B i l).price η x ^ 2 := by
    nlinarith only [sq_nonneg ((B i l).price η x - 1),sq_nonneg ((B i l).price η x)]
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans
    (he.trans (mul_le_mul_of_nonneg_left hp h.cost.le))

lemma tail {ε : ℝ} (he : 0 < ε) (i l : ℕ) (hx : x ∈ Ioc a b) (ha : A i l x)
    (hd : Real.log (K / ε) / η ≤ (B i l).deficit x) :
    (B i l).minus x ≤ ε * (1 + (B i l).price η x ^ 2) := by
  have hu : K / ε ≤ (B i l).price η x := by
    rw [← Real.exp_log (div_pos h.cost he),Box.price]
    apply Real.exp_monotone
    rw [mul_comm]
    exact (div_le_iff₀ h.positive).mp hd
  have hp := (Real.exp_pos (η * (B i l).deficit x)).le
  change 0 ≤ (B i l).price η x at hp
  have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hu) hp
  refine (max_le (neg_le_abs _) (abs_nonneg _)).trans ((h.energy i l x hx ha).trans ?_)
  linarith only [hv,he]

theorem vanishes (g : Sign B A) : Vanishes (fun i l => (B i l).negative) := by
  intro ε he
  let L := max (b-a) 0 + M
  have hl : 0 ≤ L := add_nonneg (le_max_right _ _) h.bound
  let d := ε / (L+1)
  have hd := div_pos he (add_pos_of_nonneg_of_pos hl zero_lt_one)
  change 0 < d at hd
  filter_upwards [h.cutoff g (Real.log (K/d) / η) hd] with i hi
  intro l
  have hv : d * L ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by linarith : L+1 ≠ 0))
  refine le_trans (h.integrate i l hd.le ?_) hv
  intro x hx ha
  rcases le_total ((B i l).deficit x) (Real.log (K/d) / η) with hq|hq
  · refine (max_le (neg_le.mpr (hi l x hx ha hq)) hd.le).trans ?_
    exact le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (sq_nonneg _))
  exact h.tail hd i l hx ha hq

end Deficit
end ChargeLimit.Selection
