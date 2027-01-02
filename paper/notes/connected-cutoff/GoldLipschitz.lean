import GoldRetained

/-! # Uniform Lipschitz estimate for the last physical block kernel

Vary the retained links only. The likelihoods and the predicted
configurations are fixed throughout this comparison. Neither the
number of choices nor the fine volume enters the constant.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem price_change (H : Gauge) (u v q : H.El) :
    |H.price (u*q) - H.price (v*q)| ≤ 2 * H.chord (u*v⁻¹) := by
  have hh (x y : H.El) : H.chord (x*q) - H.chord (y*q) ≤ H.chord (x*y⁻¹) := by
    have h := H.chord_triangle (x*y⁻¹) (y*q)
    rw [← mul_assoc,inv_mul_cancel_right] at h
    exact sub_le_iff_le_add.mpr h
  have hd : |H.chord (u*q) - H.chord (v*q)| ≤ H.chord (u*v⁻¹) := by
    refine abs_sub_le_iff.mpr ⟨hh u v,?_⟩
    rw [← H.chord_inv (u*v⁻¹),mul_inv_rev,inv_inv]
    exact hh v u
  have hs : |H.chord (u*q) + H.chord (v*q)| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg (H.chord_nonneg _) (H.chord_nonneg _))]
    linarith only [H.chord_le_two (u*q),H.chord_le_two (v*q)]
  have he := mul_le_mul hd hs (abs_nonneg _) (H.chord_nonneg _)
  rw [← abs_mul,mul_comm (_ - _) (_ + _),← sq_sub_sq,H.chord_price,H.chord_price,← mul_sub,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he]

section
attribute [local instance] opCStarAlgebra

theorem port_chord_dist (g h : SU2) :
    SU.group.chord (portLink g * (portLink h)⁻¹) = dist g h := by
  have hu : h.val * (h⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel h)
  have he : (g*h⁻¹).val - 1 = (g.val-h.val) * (h⁻¹).val := by
    rw [sub_mul,hu]
    rfl
  rw [← map_inv,← map_mul,port_chord,size,he,CStarRing.norm_mul_mem_unitary _
    (unitary_su h⁻¹),← dist_eq_norm]
  rfl
end

private theorem exp_difference {x y L : ℝ} (h : x-y ≤ L) :
    Real.exp x - Real.exp y ≤ L * Real.exp x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at he
  linarith only [he,mul_le_mul_of_nonneg_right h (Real.exp_pos x).le]

variable {a b : Side} (T : RG.StepData (More a) (More b)) (β : ℝ)
    {D : ℝ} (hD : |β*T.kernel.penalty| ≤ D)
include hD

private theorem noise_difference (Q : Pane a) (V W : GaugeField (a*2)) :
    let K := 2 * D * Fintype.card (Edge (Site (More a)))
    T.noise β Q (portLinks V) - T.noise β Q (portLinks W) ≤
      K * dist V W * T.noise β Q (portLinks V) := by
  intro K
  let M := Edge (Site (More a))
  let E (U : GaugeField (a*2)) (e : M) :=
    -β * T.kernel.penalty * SU.group.price (portLink (U e) * (Q e)⁻¹)
  have he : (∑ e, E V e) - (∑ e, E W e) ≤ K * dist V W := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _e : M, (D * (2 * dist V W)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold E
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul,neg_mul,abs_neg]
        refine mul_le_mul hD ?_ (abs_nonneg _) ((abs_nonneg _).trans hD)
        have h := price_change SU.group (portLink (V e)) (portLink (W e)) (Q e)⁻¹
        rw [port_chord_dist] at h
        exact h.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist V W e) (by norm_num))
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold K M
        ring
  have hn (U : GaugeField (a*2)) :
      T.noise β Q (portLinks U) =
        (∏ _e : M, (T.penaltyZ β SU.group)⁻¹) * Real.exp (∑ e, E U e) := by
    rw [RG.StepData.noise,Finset.prod_mul_distrib,Real.exp_sum]
    rfl
  rw [hn,hn,← mul_sub,mul_left_comm (K * _)]
  exact mul_le_mul_of_nonneg_left (exp_difference he)
    (Finset.prod_nonneg fun _ _ => (inv_pos.mpr (T.penaltyZ_pos _)).le)

theorem transition_difference (U : Pane b) (V W : GaugeField (a*2)) :
    let K := 2 * D * Fintype.card (Edge (Site (More a)))
    T.density β U (portLinks V) - T.density β U (portLinks W) ≤
      K * dist V W * T.density β U (portLinks V) := by
  intro K
  rw [RG.StepData.density,RG.StepData.density,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_sub,mul_left_comm (K * _)]
  exact mul_le_mul_of_nonneg_left (noise_difference T β hD _ V W) (T.likelihood_pos _ _)

theorem transition_lipschitz (hp : T.IsKernel β SU.group) (U : Pane b)
    (V W : GaugeField (a*2)) :
    let K := 2 * D * Fintype.card (Edge (Site (More a)))
    |T.density β U (portLinks V) - T.density β U (portLinks W)| ≤
      K * dist V W * Real.exp K := by
  intro K
  have hd := (abs_nonneg _).trans hD
  have hk : 0 ≤ K := by unfold K; positivity
  have h (X Y : GaugeField (a*2)) :
      T.density β U (portLinks X) - T.density β U (portLinks Y) ≤
        K * dist X Y * Real.exp K :=
    (transition_difference T β hD U X Y).trans
      (mul_le_mul_of_nonneg_left (transition_range T β hD hp U (portLinks X)).1
        (mul_nonneg hk dist_nonneg))
  exact abs_sub_le_iff.mpr ⟨h V W,by rw [dist_comm]; exact h W V⟩

end
end Paper.Occupied
