import ChargeCoreAll

/-! # The compact truncation scale and arbitrary powers of the charge radius -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper
open Filter Occupied Occupied.Excision
open scoped Topology SchwartzMap
noncomputable section
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

private theorem charge_scale_exists (R : ℕ) :
    ∃ n : ℕ, 1 ≤ (n:ℝ) ∧ (n:ℝ)^20 ≤ (R:ℝ)+1 ∧ (R:ℝ)+1 < 2^20 * (n:ℝ)^20 := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (by simp : 1 ≤ (R:ℝ)+1)
    (by norm_num : 1 < (2:ℝ)^20)
  refine ⟨2^j,?_,?_,?_⟩
  · exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ (2:ℕ)^j)
  · push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    exact hj
  · push_cast
    rw [← pow_mul,mul_comm j 20,pow_mul,← pow_succ']
    exact hj'

def chargeScale (R : ℕ) := (charge_scale_exists R).choose

theorem chargeScale_spec (R : ℕ) :
    1 ≤ (chargeScale R:ℝ) ∧ (chargeScale R:ℝ)^20 ≤ (R:ℝ)+1 ∧
      (R:ℝ)+1 < 2^20 * (chargeScale R:ℝ)^20 :=
  (charge_scale_exists R).choose_spec

theorem chargeScale_tendsto : Tendsto (fun R => (chargeScale R:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2^20 * b^20))] with R hR
  by_contra! h
  exact (chargeScale_spec R).2.2.not_ge
    ((show 2^20 * (chargeScale R:ℝ)^20 ≤ 2^20 * b^20 by gcongr).trans
      (hR.trans (le_add_of_nonneg_right zero_le_one)))

def truncateChargeTest (R : ℕ) (f : Test) : Test :=
  restrictTest (fun i : Empty => (i.elim : Space →L[ℝ] Space))
    (chargeScale R) (chargeScale_spec R).1 f

def truncateChargeWord (R : ℕ) (w : Word) : Word :=
  w.map fun p => (p.1,truncateChargeTest R p.2)

theorem truncateChargeWord_support (R : ℕ) (w : Word) :
    ∀ p ∈ truncateChargeWord R w, ∀ x ∈ tsupport p.2, ‖x‖ ≤ 2*(chargeScale R:ℝ) := by
  intro p hp x
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact fun hx => (restrict_support (fun i : Empty => (i.elim : Space →L[ℝ] Space))
    (chargeScale R) (chargeScale_spec R).1 q.2 hx).1

theorem truncateChargeWord_compact (R : ℕ) (w : Word) :
    ∀ p ∈ truncateChargeWord R w, HasCompactSupport p.2 := by
  intro p hp
  exact (isCompact_closedBall (0:Space) (2 * (chargeScale R:ℝ))).of_isClosed_subset
    (isClosed_tsupport _) (fun x hx => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact truncateChargeWord_support R w p hp x hx)

theorem truncateChargeWord_sign (R : ℕ) (w : Word) :
    chargeWordSign (truncateChargeWord R w) = chargeWordSign w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change chargeFieldSign p.1 * chargeWordSign (truncateChargeWord R w) = _
    rw [ih]
    rfl

private theorem cancel_scale (a b c t : ℝ) (hb : 0 < b) :
    a*b*(c/(b*t)) = a*c/t := by
  rw [mul_assoc,div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ hb.ne',mul_div_assoc]

theorem truncateChargeTest_rapid (f : Test) (N : ℕ) :
    Tendsto (fun R : ℕ => ((R:ℝ)+1)^N • (truncateChargeTest R f - f)) atTop (𝓝 0) := by
  let B (i : Empty) : Space →L[ℝ] Space := i.elim
  apply ((schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,m⟩ ε hε
  obtain ⟨H,hH,h⟩ := restrict_error B (fun i => i.elim) m k (20*N+1)
  let C := H * jetSize (k+(m+(20*N+1))) (m+(20*N+1)) f
  have hl : Tendsto (fun R => ((2:ℝ)^20)^N * C / (chargeScale R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop chargeScale_tendsto
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with R hR
  rw [sub_zero,← algebraMap_smul ℂ, map_smul_eq_mul, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal,abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)+1)^N),
    ← map_neg_eq_map, neg_sub]
  have h1 := (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ Space ℂ)
    (Finset.mem_Iic.mpr (le_refl (k,m))) (x:=f - truncateChargeTest R f)).trans
    (h f (fun _ hy => (hy (fun i => i.elim)).elim) (chargeScale R) (chargeScale_spec R).1)
  have hn := zero_lt_one.trans_le (chargeScale_spec R).1
  have h2 := (chargeScale_spec R).2.2.le
  apply lt_of_le_of_lt _ hR
  change _ ≤ ((2:ℝ)^20)^N * C / (chargeScale R:ℝ)
  calc
    _ ≤ (2^20 * (chargeScale R:ℝ)^20)^N * (C / (chargeScale R:ℝ)^(20*N+1)) :=
      mul_le_mul (by gcongr) h1 (apply_nonneg _ _) (by positivity)
    _ = _ := by
      rw [mul_pow,pow_succ (chargeScale R:ℝ) (20*N),pow_mul (chargeScale R:ℝ)]
      exact cancel_scale _ _ _ _ (by positivity)

end
end Paper
