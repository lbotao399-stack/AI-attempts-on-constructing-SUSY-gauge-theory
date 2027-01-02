import Paper.Target
/-! # Bounding a second sector moment by a translated four-point function

The vector may be the product of two smeared bilinears on the vacuum.
Off-diagonal estimates are only needed after integrating over sectors.
The diagonal contributes exactly one term per translate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

private theorem packing_projection {T : QuantumTheory} (h : IsWightman T)
    (v : T.H) (a : ℕ → Space) (n : ℕ) :
    (n:ℝ)^2 * ‖⟪T.vacuum,v⟫_ℂ‖^2 ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (⟪T.poincare (a i) 1 v,T.poincare (a j) 1 v⟫_ℂ).re := by
  let w := ∑ i ∈ Finset.range n, T.poincare (a i) 1 v
  have hi (i : ℕ) : ⟪T.vacuum,T.poincare (a i) 1 v⟫_ℂ = ⟪T.vacuum,v⟫_ℂ := by
    have he := (T.poincare (a i) 1).inner_map_map T.vacuum v
    rw [h.vacuum_invariant] at he
    exact he
  have he : ⟪T.vacuum,w⟫_ℂ = (n:ℂ)*⟪T.vacuum,v⟫_ℂ := by
    simp only [w,inner_sum,hi,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hc : ‖⟪T.vacuum,w⟫_ℂ‖ ≤ ‖w‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [h.vacuum_unit,one_mul])
  calc
    _ = ‖⟪T.vacuum,w⟫_ℂ‖^2 := by rw [he,norm_mul,Complex.norm_natCast,mul_pow]
    _ ≤ ‖w‖^2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = (⟪w,w⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜:=ℂ) w).symm
    _ = _ := by
      simp only [w,sum_inner]
      simp only [inner_sum,Complex.re_sum]

variable {S : Type} [MeasurableSpace S] {P : Measure S}
    (T : S → QuantumTheory) (v : ∀ s, (T s).H) (hW : ∀ᵐ s ∂P, IsWightman (T s))
    (h1 : Integrable (fun s => ⟪(T s).vacuum,v s⟫_ℂ) P)
    (h2 : Integrable (fun s => ‖v s‖^2) P)
include hW h1 h2

theorem spatial_packing_integrable :
    Integrable (fun s => ‖⟪(T s).vacuum,v s⟫_ℂ‖^2) P := by
  have hm : AEStronglyMeasurable (fun s => ‖⟪(T s).vacuum,v s⟫_ℂ‖^2) P := by
    simp only [pow_two]
    exact h1.norm.aestronglyMeasurable.mul h1.norm.aestronglyMeasurable
  refine h2.mono' hm ?_
  filter_upwards [hW] with s hs
  have hc := norm_inner_le_norm (𝕜:=ℂ) (T s).vacuum (v s)
  rw [hs.vacuum_unit,one_mul] at hc
  change ‖‖⟪(T s).vacuum,v s⟫_ℂ‖^2‖ ≤ ‖v s‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hc 2

variable (a : ℕ → Space) (K : ℝ)
    (hcross : ∀ i j : ℕ, i ≠ j →
      Integrable (fun s => (⟪(T s).poincare (a i) 1 (v s),(T s).poincare (a j) 1 (v s)⟫_ℂ).re) P ∧
      (∫ s, (⟪(T s).poincare (a i) 1 (v s),(T s).poincare (a j) 1 (v s)⟫_ℂ).re ∂P) ≤ K)
include hcross

theorem spatial_packing_finite (n : ℕ) :
    (n:ℝ)^2 * (∫ s, ‖⟪(T s).vacuum,v s⟫_ℂ‖^2 ∂P) ≤
      (n:ℝ) * (∫ s, ‖v s‖^2 ∂P) + (n:ℝ)*((n:ℝ)-1)*K := by
  let F (i j : ℕ) (s : S) :=
    (⟪(T s).poincare (a i) 1 (v s),(T s).poincare (a j) 1 (v s)⟫_ℂ).re
  let D := ∫ s, ‖v s‖^2 ∂P
  have hd (i : ℕ) : F i i = fun s => ‖v s‖^2 := by
    funext s
    unfold F
    rw [LinearIsometryEquiv.inner_map_map]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hi (i j : ℕ) : Integrable (F i j) P := by
    by_cases hij : i = j
    · rw [hij,hd]
      exact h2
    exact (hcross i j hij).1
  have hu (i j : ℕ) : (∫ s, F i j s ∂P) ≤ K + if i = j then D-K else 0 := by
    by_cases hij : i = j
    · rw [if_pos hij,hij,hd]
      change D ≤ K + (D-K)
      exact le_of_eq (by ring)
    rw [if_neg hij,add_zero]
    exact (hcross i j hij).2
  have hr (i : ℕ) := integrable_finsetSum (Finset.range n) (fun j _ => hi i j)
  have hv := spatial_packing_integrable T v hW h1 h2
  calc
    _ = ∫ s, (n:ℝ)^2 * ‖⟪(T s).vacuum,v s⟫_ℂ‖^2 ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ s, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j s ∂P := by
      refine integral_mono_ae (hv.const_mul _) (integrable_finsetSum _ (fun i _ => hr i)) ?_
      exact hW.mono (fun s hs => packing_projection hs (v s) a n)
    _ ≤ ∑ _i ∈ Finset.range n, ((n:ℝ)*K + (D-K)) := by
      rw [integral_finsetSum _ (fun i _ => hr i)]
      refine Finset.sum_le_sum fun i hii => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      refine (Finset.sum_le_sum (s:=Finset.range n) (fun j _ => hu i j)).trans_eq ?_
      simp [Finset.sum_add_distrib,Finset.mem_range.mp hii]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold D
      ring

theorem spatial_packing_bound :
    (∫ s, ‖⟪(T s).vacuum,v s⟫_ℂ‖^2 ∂P) ≤ K := by
  let M := ∫ s, ‖⟪(T s).vacuum,v s⟫_ℂ‖^2 ∂P
  let D := ∫ s, ‖v s‖^2 ∂P
  by_contra! h
  have hm : 0 < M - K := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((D-K)/(M-K)))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hn
  have he := mul_lt_mul_of_pos_left ((div_lt_iff₀ hm).mp hq) hp
  have hb : (n:ℝ)^2 * M ≤ (n:ℝ)*D + (n:ℝ)*((n:ℝ)-1)*K :=
    spatial_packing_finite T v hW h1 h2 a K hcross n
  linarith only [hb,he]

end
end Paper
