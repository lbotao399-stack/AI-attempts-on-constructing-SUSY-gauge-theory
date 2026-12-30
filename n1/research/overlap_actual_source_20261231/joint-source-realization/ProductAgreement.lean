import BlockFubini

/-! Match the local joint coefficient series to every true product profile.
Use exact block-Fubini and cofinal rectangular finite sums, plus the actual
fixed-box product seminorm bound and multilinearity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open MeasureTheory Filter Set Step16Joint Step17Prep.JointDensity.Port
namespace Step17Prep.JointRealization

theorem jetMax_continuous (d m : ℕ) : Continuous (jetMax d m : FlatTest d→ℝ) := by
  change Continuous (fun f : FlatTest d => ((Finset.range (m+1)).sup (SchwartzMap.seminorm ℂ 0)) f)
  exact Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ (Fin d→ℝ) ℂ).continuous_seminorm (0,i)

/-- For all finite partial sums, each one-point profile remains within the
fixed larger closed box on which the product source bound is given. -/
theorem partial_support {d : ℕ} (f : FlatTest d) (t : Finset (Fin d→ℤ)) :
    tsupport (partialModes (origin d) margin (by norm_num [margin]) f t) ⊆ closedCube d (origin d) := by
  apply closure_minimal _ (cube_closed _)
  intro x hx
  by_contra hn
  apply hx
  rw [partialModes_apply]
  have hm := jointCutoff_zero_outside (origin d) margin (by norm_num [margin]) x hn
  simp only [cutoffMode,hm,zero_mul,mul_zero,Finset.sum_const_zero]

/-- Exact locally bounded multilinear map is continuous along sequences/nets
of profiles with their supports in one common closed cube. This uses no
unproved global Schwartz uniform estimate. -/
theorem box_product_tendsto {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C)
    {I : Type} {l : Filter I} (g : Fin k→FlatTest 4) (fn : I→Fin k→FlatTest 4)
    (hg : ∀j,tsupport (g j)⊆closedCube 4 (origin 4))
    (hf : ∀t j,tsupport (fn t j)⊆closedCube 4 (origin 4))
    (ht : ∀j,Tendsto (fun t=>fn t j) l (𝓝 (g j))) :
    Tendsto (fun t=>W (fn t)) l (𝓝 (W g)) := by
  classical
  let z (s : Finset (Fin k)) (t : I) (j : Fin k) : FlatTest 4 :=
    if j∈s then fn t j-g j else g j
  have hz (s : Finset (Fin k)) (t : I) (j : Fin k) : tsupport (z s t j)⊆closedCube 4 (origin 4) := by
    by_cases hj : j∈s
    · simp only [z,hj,if_true]
      exact (tsupport_sub ((fn t j) : (Fin 4→ℝ)→ℂ) ((g j) : (Fin 4→ℝ)→ℂ)).trans (union_subset (hf t j) (hg j))
    · simp [z,hj,hg j]
  have hs (s : Finset (Fin k)) : Tendsto (fun t=>W (z s t)) l
      (𝓝 (if s=∅ then W g else 0)) := by
    by_cases he : s=∅
    · subst s
      simpa [z] using (tendsto_const_nhds : Tendsto (fun _ : I=>W g) l (𝓝 (W g)))
    · rw [if_neg he]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hjet (j : Fin k) : Tendsto (fun t=>jetMax 4 m (z s t j)) l (𝓝 (if j∈s then 0 else jetMax 4 m (g j))) := by
        by_cases hj : j∈s
        · simp only [z,hj,if_true]
          have hh : Tendsto (fun t=>fn t j-g j) l (𝓝 0) := by simpa using (ht j).sub (tendsto_const_nhds (x:=g j))
          simpa [Function.comp_def] using (jetMax_continuous 4 m).continuousAt.tendsto.comp hh
        · simp [z,hj,tendsto_const_nhds]
      have hb := tendsto_finsetProd Finset.univ (fun j _=>hjet j)
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hp : (∏ j : Fin k,if j∈s then (0:ℝ) else jetMax 4 m (g j))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hp] at hb
      have hb' : Tendsto (fun t=>C*∏j,jetMax 4 m (z s t j)) l (𝓝 0) := by simpa using tendsto_const_nhds.mul hb
      exact squeeze_zero (fun t=>norm_nonneg _) (fun t=>hW _ (hz s t)) hb'
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Finset (Fin k))) (fun s _=>hs s)
  have hsum_eq : (∑ s : Finset (Fin k), if s=∅ then W g else 0) = W g := by simp
  rw [hsum_eq] at hsum
  have he (t : I) : W (fn t)=∑ s : Finset (Fin k),W (z s t) := by
    have hfg : fn t = (fn t-g)+g := (sub_add_cancel _ _).symm
    rw [hfg,W.map_add_univ]
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
  exact hsum.congr' (Eventually.of_forall (fun t=>(he t).symm))

/-- Rectangular finite frequency sets are cofinal in the full joint frequency
filter, for the exact block-equivalence indexing. -/
def rectangle (k : ℕ) (t : Finset (Fin 4→ℤ)) : Finset (Fin (4*k)→ℤ) :=
  (Fintype.piFinset (fun _ : Fin k=>t)).map (blockEquiv k ℤ).symm.toEmbedding

theorem mem_rectangle {k : ℕ} {t : Finset (Fin 4→ℤ)} {n : Fin (4*k)→ℤ} :
    n∈rectangle k t ↔ ∀ j : Fin k,positionBlock n j∈t := by
  classical
  unfold rectangle
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v,hv,h⟩
    change (blockEquiv k ℤ).symm v=n at h
    subst n
    intro j
    rw [show positionBlock ((blockEquiv k ℤ).symm v) j=v j from congrFun ((blockEquiv k ℤ).apply_symm_apply v) j]
    exact Fintype.mem_piFinset.mp hv j
  · intro hn
    exact ⟨blockEquiv k ℤ n,Fintype.mem_piFinset.mpr hn,(blockEquiv k ℤ).symm_apply_apply n⟩

theorem rectangle_tendsto (k : ℕ) : Tendsto (rectangle k) atTop atTop := by
  classical
  apply tendsto_atTop_atTop.mpr
  intro f
  let t : Finset (Fin 4→ℤ) := f.biUnion (fun n=>(Finset.univ : Finset (Fin k)).image (positionBlock n))
  refine ⟨t,?_⟩
  intro t' ht n hn
  apply mem_rectangle.mpr
  intro j
  apply ht
  exact Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

/-- Match each finite rectangular coefficient sum to the multilinear source
on the actual one-point Fourier partial sums. -/
theorem rectangular_partial {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (g : Fin k→FlatTest 4) (f : BoxTest (4*k))
    (hp : ∀ x,(f : FlatTest (4*k)) x=∏j,g j (positionBlock x j)) (t : Finset (Fin 4→ℤ)) :
    (∑ n ∈ rectangle k t,kernelTerm W f n)=
      W (fun j=>partialModes (origin 4) margin (by norm_num [margin]) (g j) t) := by
  classical
  unfold rectangle
  rw [Finset.sum_map]
  unfold partialModes
  rw [W.map_sum_finset]
  apply Finset.sum_congr rfl
  intro v hv
  change kernelTerm W f ((blockEquiv k ℤ).symm v) = _
  unfold kernelTerm
  rw [cubeCoeff_product _ _ _ hp,W.map_smul_univ,smul_eq_mul]
  have hb (j : Fin k) : positionBlock ((blockEquiv k ℤ).symm v) j=v j := congrFun ((blockEquiv k ℤ).apply_symm_apply v) j
  simp only [hb]
  congr 1
  congr 1
  funext j
  unfold blockMode
  rw [hb]

/-- The constructed joint distribution matches every original compact
product profile on its fixed box. No assumed equality with a joint CLM. -/
theorem boxKernel_product {k : ℕ} (hk : 0<k) (W : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ)
    (m : ℕ) (C : ℝ) (hC : 0≤C) (hW : BoxProductBound W m C)
    (g : Fin k→BoxTest 4) (f : BoxTest (4*k))
    (hp : ∀ x,(f : FlatTest (4*k)) x=∏j,(g j : FlatTest 4) (positionBlock x j)) :
    boxKernel hk W m C hC hW f = W (fun j => (g j : FlatTest 4)) := by
  let G : Fin k→FlatTest 4 := fun j=>g j
  let fn (t : Finset (Fin 4→ℤ)) : Fin k→FlatTest 4 := fun j=>partialModes (origin 4) margin (by norm_num [margin]) (G j) t
  have hg (j : Fin k) : tsupport (G j)⊆closedCube 4 (origin 4) := (g j).property.trans middle_in_closed
  have ht (j : Fin k) : Tendsto (fun t=>fn t j) atTop (𝓝 (G j)) := by
    apply partialModes_tendsto (origin 4) margin (by norm_num [margin]) (G j) (box_compact (g j)) ((g j).property.trans middle_in_open)
    intro x hx i
    have h := abs_le.mp ((g j).property (subset_tsupport (G j) hx) i)
    simp only [origin,margin]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hw := box_product_tendsto W m C hC hW G fn hg (fun t j=>partial_support (G j) t) ht
  have hs := (kernelTerm_summable hk W m C hC hW f).hasSum.comp (rectangle_tendsto k)
  change Tendsto (fun t=>∑ n ∈ rectangle k t,kernelTerm W f n) atTop (𝓝 (boxKernel hk W m C hC hW f)) at hs
  have he (t : Finset (Fin 4→ℤ)) : (∑ n ∈ rectangle k t,kernelTerm W f n)=W (fn t) := rectangular_partial W G f hp t
  exact tendsto_nhds_unique (hs.congr' (Eventually.of_forall he)) hw

#print axioms box_product_tendsto
#print axioms rectangle_tendsto
#print axioms rectangular_partial
#print axioms boxKernel_product
end Step17Prep.JointRealization
