import XuGap.ActualEnergyWindow
import XuGap.ActualOriginalNativeBlocks
import XuGap.ActualOriginalPositiveColumn
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

def actualEvenWindow (e : ℝ) (n : ℕ) := actualEnergyWindow S e (2*n)

theorem actualEvenWindow_sum (e : ℝ) (he : 0≤e) (N : ℕ) :
    ∑ n∈Finset.range (N+1), actualEvenWindow S e n=S.cut (e*(2*((N:ℝ)+1))) := by
  induction N with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,actualEvenWindow,mul_zero,
      actualEnergyWindow_eq S e he,if_true,sub_zero,Nat.cast_zero,zero_add,mul_one]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,actualEvenWindow,actualEnergyWindow_eq S e he]
    rw [if_neg (by omega : 2*(N+1)≠0)]
    push_cast
    rw [show e*(2*((N:ℝ)+1)+2)=e*(2*((N:ℝ)+1+1)) by ring]
    abel

def actualEvenWindowCore (e : ℝ) (n : ℕ) : H→ₗ[ℂ] S.resolution.smooth :=
  originalSmoothCut S (e*((2*n:ℕ)+2)) -
    if 2*n=0 then 0 else originalSmoothCut S (e*(2*n:ℕ))

theorem actualEvenWindowCore_apply (e : ℝ) (he : 0≤e) (n : ℕ) (v : H) :
    (actualEvenWindowCore S e n v:H)=actualEvenWindow S e n v := by
  unfold actualEvenWindowCore actualEvenWindow
  rw [actualEnergyWindow_eq S e he]
  by_cases hn : 2*n=0 <;> simp only [hn,if_pos,if_neg,LinearMap.sub_apply,LinearMap.zero_apply,
    Submodule.coe_sub,Submodule.coe_zero,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply]
  all_goals rfl

theorem actualEvenWindowCore_sum (e : ℝ) (he : 0≤e) (N : ℕ) (v : H) :
    ∑ n∈Finset.range (N+1), actualEvenWindowCore S e n v =
      originalSmoothCut S (e*(2*((N:ℝ)+1))) v := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp_rw [actualEvenWindowCore_apply S e he,← ContinuousLinearMap.sum_apply,actualEvenWindow_sum S e he]
  rfl

theorem actualEvenWindow_cut_tendsto (e : ℝ) (he : 0<e) (v : H) :
    Tendsto (fun N:ℕ=>S.cut (e*(2*((N:ℝ)+1))) v) atTop (𝓝 v) := by
  let w : ℕ→ℝ := fun N=>e*(2*((N:ℝ)+1))
  have ht : Tendsto w atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>e*(n:ℝ)) (fun n=> ?_)
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop he)
    change e*(n:ℝ)≤e*(2*((n:ℝ)+1))
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) he.le
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (S.cut_tendsto v)) (δ/2) (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ))] with n hn
  have hkn := hk k le_rfl
  rw [dist_eq_norm] at hkn ⊢
  have hcomp : S.cut (w n) (S.cut k v)=S.cut k v :=
    DFunLike.congr_fun (S.nested_reverse_actual hn) v
  change ‖S.cut (w n) v-v‖<δ
  have hEq : S.cut (w n) v-v=S.cut (w n) (v-S.cut k v)-(v-S.cut k v) := by
    rw [map_sub,hcomp]
    abel
  rw [hEq]
  have hcontract := (S.cut_band (w n)).apply (v-S.cut k v)
  have htriangle := norm_sub_le (S.cut (w n) (v-S.cut k v)) (v-S.cut k v)
  rw [norm_sub_rev v] at hcontract htriangle
  exact htriangle.trans_lt (by linarith)

theorem actualOriginalProduct_unCut_bound (e : ℝ) (he : 0<e)
    (F FA G : Module.End ℂ S.resolution.smooth)
    (hFA : ∀ x y:S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(FA y:H)⟫_ℂ)
    (v : H) (w : S.resolution.smooth)
    (d : ℕ→ℝ) (hd : ∀ n,0≤d n) (hSum : Summable d)
    (hRow : ∀ n,‖(F (actualEvenWindowCore S e n (G w)):H)‖≤d n*‖v‖) :
    ‖(F (G w):H)‖≤(∑' n,d n)*‖v‖ := by
  let a := F (G w)
  let z (N:ℕ) := ∑ n∈Finset.range (N+1), F (actualEvenWindowCore S e n (G w))
  have hEq (N:ℕ) : z N=F (originalSmoothCut S (e*(2*((N:ℝ)+1))) (G w)) := by
    dsimp [z]
    rw [← map_sum,actualEvenWindowCore_sum S e he.le]
  have hB (N:ℕ) : ‖(z N:H)‖≤(∑' n,d n)*‖v‖ := by
    change ‖((∑ n∈Finset.range (N+1),F (actualEvenWindowCore S e n (G w)) : S.resolution.smooth) : H)‖≤_
    rw [Submodule.coe_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _=>hRow n)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Summable.sum_le_tsum _ (fun n _=>hd n) hSum) (norm_nonneg _)
  have hPair (N:ℕ) : ⟪(z N:H),(a:H)⟫_ℂ =
      ⟪S.cut (e*(2*((N:ℝ)+1))) (G w),(FA a:H)⟫_ℂ := by rw [hEq,hFA];rfl
  have hT : Tendsto (fun N=>⟪(z N:H),(a:H)⟫_ℂ) atTop (𝓝 (⟪(a:H),(a:H)⟫_ℂ)) := by
    simp_rw [hPair]
    rw [show ⟪(a:H),(a:H)⟫_ℂ=⟪(G w:H),(FA a:H)⟫_ℂ from hFA (G w) a]
    exact (actualEvenWindow_cut_tendsto S e he (G w)).inner tendsto_const_nhds
  have hL : RCLike.re ⟪(a:H),(a:H)⟫_ℂ≤(∑' n,d n)*‖v‖*‖(a:H)‖ :=
    le_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp hT)
      (Eventually.of_forall fun N=>(RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB N) (norm_nonneg _))))
  by_cases h0 : (a:H)=0
  · change ‖(a:H)‖≤_
    rw [h0,norm_zero]
    exact mul_nonneg (tsum_nonneg hd) (norm_nonneg _)
  have ha : 0<‖(a:H)‖ := norm_pos_iff.mpr h0
  rw [inner_self_eq_norm_sq,sq] at hL
  exact le_of_mul_le_mul_right hL ha

#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_sum
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindowCore_apply
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindowCore_sum
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_cut_tendsto
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalProduct_unCut_bound
end ActualUltraPreHilbert
end XuGap