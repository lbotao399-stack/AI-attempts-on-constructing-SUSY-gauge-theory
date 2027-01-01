import ChargeLimit.TiltCoord

/-! One smooth function dominates every excursion of the sup norm. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

def envelope (κ a : ℝ) (x : Space I) := ∑ i, pair κ a (x i)

lemma pair_regular (r κ a : ℝ) (i : I) : Regular r (fun x : Space I => pair κ a (x i)) := by
  intro x _
  unfold pair
  fun_prop

lemma envelope_regular (r κ a : ℝ) : Regular r (envelope (I:=I) κ a) :=
  fun x hx => tendsto_finsetSum _ fun i _ => pair_regular _ _ _ i x hx

lemma pair_ge (hk : 0 < κ) (ha : 0 < a) {y : ℝ} (hy : a ≤ |y|) : 1 ≤ pair κ a y := by
  unfold pair
  rcases le_abs.mp hy with hl|hl
  · refine le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr ?_) (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ κ*a by positivity)]
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp_iff.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ κ*a by positivity)]

lemma envelope_pos (κ a : ℝ) (x : Space I) : 0 ≤ envelope κ a x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma envelope_ge (hk : 0 < κ) (ha : 0 < a) (hx : a ≤ ‖x‖) : 1 ≤ envelope κ a x := by
  have he := mt (pi_norm_lt_iff ha).mpr (not_lt.mpr hx)
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [Real.norm_eq_abs] at hi
  apply (pair_ge hk ha hi).trans
  exact Finset.single_le_sum (f:=fun i => pair κ a (x i))
    (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i)

lemma Lower.envelope_bound (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r) (hk : 0 < κ)
    (hd : Potential r V) (hc : Centered r V) (a : ℝ) :
    mean r V (envelope κ a) ≤ 2 * Fintype.card I * Real.exp (-κ*a^2/2) := by
  unfold envelope
  rw [mean_sum hr hd (u:=fun i x => pair κ a (x i)) (pair_regular r κ a)]
  apply (Finset.sum_le_sum (fun i _ => hs.pair_bound hr hk hd hc a i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end ChargeLimit.Brascamp.Mesh
