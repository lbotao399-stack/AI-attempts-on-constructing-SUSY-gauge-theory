import XuGap.ActualOriginalProductRows
import XuGap.ActualFiniteBandUltralimitNativeWindow
import XuGap.ActualDifferenceKernel
noncomputable section
set_option maxHeartbeats 1000000
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

theorem actualOriginalEvenRow_native (e : ℕ→ℝ) (he : ∀ i,0≤e i)
    (F : ℕ→Module.End ℂ S.resolution.smooth)
    (hsize : ∀ l m : ℕ,∃ C : ℝ,0≤C ∧ ∀ i v,‖originalNativeFieldBlock S e F l m i v‖≤C*‖v‖)
    (htail : ∀ (m:ℕ) (δ:ℝ),0<δ→∃ N:ℕ,∀ n k,N≤n→N≤k→∀ i v,
      ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖≤δ*‖v‖)
    (j k i : ℕ) (v : H) :
    nativeWindowData S e (actualOriginalNativeBlocks S e he F hsize htail) (2*j) (2*k) i v =
      actualEvenWindow S (e i) j (F i (actualEvenWindowCore S (e i) k v)) := by
  unfold nativeWindowData actualEvenWindow actualEvenWindowCore
  rw [actualEnergyWindow_eq S (e i) (he i)]
  by_cases hj : 2*j=0 <;> by_cases hk : 2*k=0
  all_goals
    simp only [hj,hk,if_true,if_false,or_true,or_false,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,
      LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,add_zero,map_sub,map_zero,
      actualOriginalNativeBlocks_apply]
  all_goals (push_cast; try simp only [zero_add,map_sub,Submodule.coe_sub,Nat.cast_zero]; try abel)

theorem actualBlock_weighted_decay (m j k : ℕ) {C : ℝ} (hC : 0≤C) :
    C*(1+(j:ℝ)+k)^m/(1+|(j:ℝ)-k|)^(m+2)≤
      (2^m*C*(1+(k:ℝ))^m)*(1/(1+|(j:ℝ)-k|)^2) := by
  have a : 1+(j:ℝ)+k≤2*(1+(k:ℝ))*(1+|(j:ℝ)-k|) := by
    nlinarith [le_abs_self ((j:ℝ)-k),abs_nonneg ((j:ℝ)-k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k))]
  have hp : 0<1+|(j:ℝ)-k| := by positivity
  apply (div_le_iff₀ (pow_pos hp _)).2
  calc
    _ ≤ C*(2*(1+(k:ℝ))*(1+|(j:ℝ)-k|))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _) hC
    _ = _ := by rw [mul_pow,mul_pow,pow_add]; field_simp; ring

theorem actualEvenWindow_wholeColumn (e : ℝ) (he : 0<e)
    (F : Module.End ℂ S.resolution.smooth) (k : ℕ) (v : H)
    (m : ℕ) {C : ℝ} (hC : 0≤C)
    (hRow : ∀ j:ℕ, ‖actualEvenWindow S e j (F (actualEvenWindowCore S e k v))‖≤
      C*(1+((2*j:ℕ):ℝ) +((2*k:ℕ):ℝ))^m/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(m+2)*‖v‖) :
    ‖(F (actualEvenWindowCore S e k v):H)‖≤4*2^m*C*(1+((2*k:ℕ):ℝ))^m*‖v‖ := by
  let w : H := F (actualEvenWindowCore S e k v)
  apply le_of_tendsto (actualEvenWindow_cut_tendsto S e he w).norm
  filter_upwards with N
  rw [← actualEvenWindow_sum S e he.le N,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _=>hRow j).trans ?_)
  have hb (j:ℕ) : C*(1+((2*j:ℕ):ℝ)+(2*k:ℕ))^m/(1+|((2*j:ℕ):ℝ)-(2*k:ℕ)|)^(m+2)*‖v‖≤
      (2^m*C*(1+((2*k:ℕ):ℝ))^m*‖v‖)*(1/(1+|((2*j:ℕ):ℝ)-(2*k:ℕ)|)^2) :=
    (mul_le_mul_of_nonneg_right (actualBlock_weighted_decay m (2*j) (2*k) hC) (norm_nonneg v)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun j _=>hb j).trans ?_
  rw [← Finset.mul_sum]
  have hs :
      ∑ j∈Finset.range (N+1),1/(1+|((2*j:ℕ):ℝ)-(2*k:ℕ)|)^2≤4 := by
    calc
      _ = ∑ j∈(Finset.range (N+1)).image (fun j:ℕ=>2*j),1/(1+|(j:ℝ)-(2*k:ℕ)|)^2 := by
        symm
        apply Finset.sum_image
        intro a _ b _ hab
        omega
      _ ≤ ∑ j∈Finset.range (2*N+1),1/(1+|(j:ℝ)-(2*k:ℕ)|)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hj
          simp only [Finset.mem_range] at ha ⊢
          omega
        · intro j _ _
          positivity
      _ ≤ 4 := actualDifferenceKernel_col (2*k) (2*N+1)
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalEvenRow_native
#print axioms XuGap.ActualUltraPreHilbert.actualBlock_weighted_decay
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_wholeColumn
end ActualUltraPreHilbert
end XuGap