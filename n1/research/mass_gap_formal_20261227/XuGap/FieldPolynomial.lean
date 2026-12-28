import XuGap.TowerDomain
import XuGap.DenseShift

/-!
# One energy order per smear, obtained by Baire
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {N : Module.End ℂ D}

theorem CoreField.witness (F : CoreField D) (hn : ∀ x, ‖x‖ ≤ ‖N x‖)
    (h : ¬ F.Polynomial N) (n : ℕ) :
    ∃ x : D, ep N n x ≤ 1/((n:ℝ)+1) ∧ (n:ℝ) < ‖F.act x‖ := by
  have hx : ∃ v, ((n:ℝ)+1)^2 * ep N n v < ‖F.act v‖ := by
    by_contra he
    push_neg at he
    exact h ⟨n,_,sq_nonneg _,he⟩
  obtain ⟨v,hv⟩ := hx
  have hz : v ≠ 0 := by
    intro he
    simp [he,ep] at hv
  have hp := (norm_pos_iff.mpr hz).trans_le (ep_includes hn n v)
  let c := 1 / (((n:ℝ)+1) * ep N n v)
  have hc : 0 < c := by unfold c; positivity
  have he : c * ep N n v = 1 / ((n:ℝ)+1) := by
    unfold c
    field_simp
    exact mul_comm _ _
  refine ⟨(c : ℂ) • v,?_,?_⟩
  · rw [ep,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact he.le
  · rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
    refine lt_of_lt_of_le (lt_add_one (n:ℝ)) ?_
    unfold c
    rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < ((n:ℝ)+1) * ep N n v)]
    exact (show ((n:ℝ)+1) * ep N n v * ((n:ℝ)+1) = ((n:ℝ)+1)^2 * ep N n v by
      ring).trans_le hv.le

theorem TowerDomain.polynomial [CompleteSpace H] (hd : TowerDomain N)
    (hn : ∀ x, ‖x‖ ≤ ‖N x‖) (F : CoreField D) : F.Polynomial N := by
  by_contra h
  choose x hx hF using F.witness hn h
  have ht : ∀ k, Tendsto (fun n => ep N k (x n)) atTop (𝓝 0) := by
    intro k
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _)
      ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k] with n hn'
    exact (ep_mono hn hn' _).trans (hx n)
  obtain ⟨c,hc⟩ := hd.sequential F ht
  obtain ⟨n,hb,he⟩ := (hc.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c))).exists
  exact not_le.mpr (hF n) (hb.trans he)

#print axioms XuGap.CoreField.witness
#print axioms XuGap.TowerDomain.polynomial

end XuGap
