import XuGap.ActualOriginalPositiveColumn
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i, 0<e i)

omit [CompleteSpace H] in
include hp in
theorem originalNativeColumn_tendsto (F : ℕ→Module.End ℂ S.resolution.smooth)
    (m i : ℕ) (v : H) :
    Tendsto (fun n : ℕ => originalNativeFieldBlock S e F n m i v) atTop
      (𝓝 (originalUncutColumn S e F m i v)) := by
  change Tendsto (fun n : ℕ => S.cut (e i*(n:ℝ)) (F i (originalSmoothCut S (e i*m) v):H))
    atTop (𝓝 (F i (originalSmoothCut S (e i*m) v):H))
  let w : H := F i (originalSmoothCut S (e i*m) v)
  have ht : Tendsto (fun n : ℕ => e i*(n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (hp i)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (S.cut_tendsto w)) (δ/2) (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ))] with n hn
  have hkn := hk k le_rfl
  rw [dist_eq_norm] at hkn ⊢
  have hcomp : S.cut (e i*n) (S.cut k w) = S.cut k w :=
    DFunLike.congr_fun (S.nested_reverse_actual hn) w
  have hEq : S.cut (e i*n) w-w =
      S.cut (e i*n) (w-S.cut k w)-(w-S.cut k w) := by
    rw [map_sub,hcomp]
    abel
  rw [hEq]
  have hcontract := (S.cut_band (e i*n)).apply (w-S.cut k w)
  have htriangle := norm_sub_le (S.cut (e i*n) (w-S.cut k w)) (w-S.cut k w)
  rw [norm_sub_rev w] at hcontract htriangle
  exact htriangle.trans_lt (by linarith)

omit [CompleteSpace H] in
include hp in
theorem originalNativeColumn_uniform (F : ℕ→Module.End ℂ S.resolution.smooth)
    (hsize : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (htail : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ i v, ‖originalUncutColumn S e F m i v‖≤C*‖v‖ := by
  obtain ⟨N,hN⟩ := htail m 1 zero_lt_one
  obtain ⟨C,hC,hS⟩ := hsize N m
  refine ⟨C+1,by positivity,fun i v => ?_⟩
  have ht := (originalNativeColumn_tendsto S e hp F m i v).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN n N hn le_rfl i v
  have h' := norm_sub_norm_le (originalNativeFieldBlock S e F n m i v)
      (originalNativeFieldBlock S e F N m i v)
  linarith [hS i v,show (C+1)*‖v‖=C*‖v‖+‖v‖ by ring]

omit [CompleteSpace H] in
include hp in
theorem originalNativeColumn_tail (F : ℕ→Module.End ℂ S.resolution.smooth)
    (htail : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (m : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ i v,
      ‖originalUncutColumn S e F m i v-originalNativeFieldBlock S e F n m i v‖≤δ*‖v‖ := by
  obtain ⟨N,hN⟩ := htail m δ hδ
  refine ⟨N,fun n hn i v => ?_⟩
  have ht := ((originalNativeColumn_tendsto S e hp F m i v).sub_const
    (originalNativeFieldBlock S e F n m i v)).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hN k n hk hn i v

#print axioms XuGap.ActualUltraPreHilbert.originalNativeColumn_tendsto
#print axioms XuGap.ActualUltraPreHilbert.originalNativeColumn_uniform
#print axioms XuGap.ActualUltraPreHilbert.originalNativeColumn_tail
end ActualUltraPreHilbert
end XuGap
