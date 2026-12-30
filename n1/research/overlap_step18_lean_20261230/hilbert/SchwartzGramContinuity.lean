import SchwartzTensor

/-!
# Joint-test continuity of the actual reflected canonical Gram

The donor Hilbert completion receives limits in the full Schwartz topology,
not merely pointwise limits. The explicit external tensor product is jointly
continuous by weighted Leibniz seminorm estimates. Reflection (including
conjugation) is continuous because it is a composition of Schwartz CLMs over
ℂ or ℝ as appropriate. The final source Gram limit is a finite sum of
continuous linear distributions on the literal concatenated reflected tests.
-/
open Filter
open scoped SchwartzMap Topology ContDiff
namespace Step18.Canonical
noncomputable section

private theorem proj_deriv_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : 𝓢(F,ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (i:=n) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Explicit polynomial of finitely many Schwartz seminorms (weighted Leibniz). -/
def productBound {k l : ℕ} (r n : ℕ) (f : JointTest k) (g : JointTest l) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
    ((SchwartzMap.seminorm ℂ r i f) * (SchwartzMap.seminorm ℂ 0 (n-i) g) +
     (SchwartzMap.seminorm ℂ 0 i f) * (SchwartzMap.seminorm ℂ r (n-i) g))

/-- The same finite polynomial that supplies rapid decay bounds the actual
Schwartz seminorm of the product. -/
theorem productSchwartz_seminorm_le {k l : ℕ} (r n : ℕ)
    (f : JointTest k) (g : JointTest l) :
    SchwartzMap.seminorm ℂ r n (productSchwartz f g) ≤ productBound r n f g := by
  apply SchwartzMap.seminorm_le_bound
  · unfold productBound
    positivity
  · intro x
    change ‖x‖^r * ‖iteratedFDeriv ℝ n (fun x : Configuration k × Configuration l => f x.1 * g x.2) x‖ ≤ _
    have hmul := norm_iteratedFDeriv_mul_le
      ((f.smooth ⊤).comp (show ContDiff ℝ ∞ (Prod.fst : Configuration k × Configuration l → Configuration k) by fun_prop))
      ((g.smooth ⊤).comp (show ContDiff ℝ ∞ (Prod.snd : Configuration k × Configuration l → Configuration l) by fun_prop))
      x (n:=n) (by exact_mod_cast le_top)
    apply le_trans (mul_le_mul_of_nonneg_left hmul (by positivity))
    rw [Finset.mul_sum]
    unfold productBound
    apply Finset.sum_le_sum
    intro i hi
    have hf := proj_deriv_bound (ContinuousLinearMap.fst ℝ (Configuration k) (Configuration l))
      (ContinuousLinearMap.norm_fst_le _ _ _) f i x
    have hg := proj_deriv_bound (ContinuousLinearMap.snd ℝ (Configuration k) (Configuration l))
      (ContinuousLinearMap.norm_snd_le _ _ _) g (n-i) x
    have ht := tensor_weighted_term f g r i (n-i) x
    change ‖x‖^r * ((n.choose i:ℝ) * _ * _) ≤ _
    calc
      _ ≤ ‖x‖^r * ((n.choose i:ℝ) * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by gcongr <;> assumption
      _ = (n.choose i:ℝ) * (‖x‖^r * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n-i) g x.2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

private theorem seminorm_cont {k : ℕ} (r n : ℕ) :
    Continuous (SchwartzMap.seminorm ℂ r n : JointTest k → ℝ) :=
  (schwartz_withSeminorms ℂ (Configuration k) ℂ).continuous_seminorm (r,n)

/-- The finite upper-bound polynomial is continuous in the two tests. -/
theorem productBound_continuous {k l : ℕ} (r n : ℕ) :
    Continuous (fun p : JointTest k × JointTest l => productBound r n p.1 p.2) := by
  unfold productBound
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (((seminorm_cont r i).comp continuous_fst).mul
    ((seminorm_cont 0 (n-i)).comp continuous_snd) |>.add
      (((seminorm_cont 0 i).comp continuous_fst).mul
        ((seminorm_cont r (n-i)).comp continuous_snd)))

@[simp] theorem productBound_zero_left {k l : ℕ} (r n : ℕ) (g : JointTest l) :
    productBound r n (0 : JointTest k) g = 0 := by simp [productBound]
@[simp] theorem productBound_zero_right {k l : ℕ} (r n : ℕ) (f : JointTest k) :
    productBound r n f (0 : JointTest l) = 0 := by simp [productBound]

/-- Exact bilinear difference, including simultaneous variation of both tests. -/
theorem productSchwartz_sub {k l : ℕ}
    (f f' : JointTest k) (g g' : JointTest l) :
    productSchwartz f' g' - productSchwartz f g =
      productSchwartz (f'-f) g' + productSchwartz f (g'-g) := by
  ext x
  change f' x.1 * g' x.2 - f x.1 * g x.2 = (f' x.1-f x.1)*g' x.2 + f x.1*(g' x.2-g x.2)
  ring

/-- Joint convergence for the product on arbitrary filters (not just pointwise
convergence, and not just separately continuous in its arguments). -/
theorem productSchwartz_tendsto {k l : ℕ} {ι : Type*} {F : Filter ι}
    {f : JointTest k} {g : JointTest l} {fn : ι → JointTest k} {gn : ι → JointTest l}
    (hf : Tendsto fn F (𝓝 f)) (hg : Tendsto gn F (𝓝 g)) :
    Tendsto (fun i => productSchwartz (fn i) (gn i)) F (𝓝 (productSchwartz f g)) := by
  apply ((schwartz_withSeminorms ℂ (Configuration k × Configuration l) ℂ).tendsto_nhds _ _).mpr
  rintro ⟨r,n⟩ ε hε
  have hf0 : Tendsto (fun i => fn i - f) F (𝓝 0) := by simpa using hf.sub (tendsto_const_nhds (x := f))
  have hg0 : Tendsto (fun i => gn i - g) F (𝓝 0) := by simpa using hg.sub (tendsto_const_nhds (x := g))
  have hleft : Tendsto (fun i => productBound r n (fn i - f) (gn i)) F (𝓝 0) := by
    simpa [Function.comp_def] using (productBound_continuous r n).continuousAt.tendsto.comp (hf0.prodMk_nhds hg)
  have hright : Tendsto (fun i => productBound r n f (gn i-g)) F (𝓝 0) := by
    simpa [Function.comp_def] using (productBound_continuous r n).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hg0)
  have hall : Tendsto (fun i => productBound r n (fn i - f) (gn i) + productBound r n f (gn i-g)) F (𝓝 0) := by
    simpa using hleft.add hright
  filter_upwards [hall.eventually_lt_const hε] with i hi
  change SchwartzMap.seminorm ℂ r n (productSchwartz (fn i) (gn i) - productSchwartz f g) < ε
  rw [productSchwartz_sub]
  calc
    _ ≤ SchwartzMap.seminorm ℂ r n (productSchwartz (fn i-f) (gn i)) +
      SchwartzMap.seminorm ℂ r n (productSchwartz f (gn i-g)) := map_add_le_add _ _ _
    _ ≤ _ := add_le_add (productSchwartz_seminorm_le r n _ _) (productSchwartz_seminorm_le r n _ _)
    _ < ε := hi

/-- Actual concatenated test, with the topology inherited through the split CLM. -/
theorem schwartzTensor_tendsto {k l : ℕ} {ι : Type*} {F : Filter ι}
    {f : JointTest k} {g : JointTest l} {fn : ι → JointTest k} {gn : ι → JointTest l}
    (hf : Tendsto fn F (𝓝 f)) (hg : Tendsto gn F (𝓝 g)) :
    Tendsto (fun i => schwartzTensor (fn i) (gn i)) F (𝓝 (schwartzTensor f g)) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (splitCLE k l)).continuous.continuousAt.tendsto.comp
    (productSchwartz_tendsto hf hg)

/-- Reflect and conjugate over the real scalar structure; no illicit assumption
that complex conjugation is complex-linear. -/
theorem reflectedTest_continuous {k : ℕ} (axis : Fin 4) (u : ℝ) :
    Continuous (fun f : JointTest k => reflectedTest axis u f) :=
  (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous.comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reverseFlipCLE k axis)).continuous.comp
      (SchwartzMap.compSubConstCLM ℂ (fun _ => normalShift axis (2*u) 0)).continuous)

/-- Continuity in the actual finite label expansion of the same canonical
reflected hierarchy. Only the profiles vary; their labels and lengths are fixed. -/
theorem sourceGram_tendsto {k l : ℕ} {ι : Type*} {F : Filter ι}
    (S : Hierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (a : Fin k → Paper.Field) (b : Fin l → Paper.Field)
    {f : JointTest k} {g : JointTest l} {fn : ι → JointTest k} {gn : ι → JointTest l}
    (hf : Tendsto fn F (𝓝 f)) (hg : Tendsto gn F (𝓝 g)) :
    Tendsto (fun i => sourceGram S actualJointTensor R axis u ⟨k,a,fn i⟩ ⟨l,b,gn i⟩) F
      (𝓝 (sourceGram S actualJointTensor R axis u ⟨k,a,f⟩ ⟨l,b,g⟩)) := by
  unfold sourceGram
  change Tendsto (fun i => ∑ m : Fin k → Paper.Field,
    (∏ j, R.coeff axis (a j.rev) (m j)) *
      S (k+l) (Fin.append m b) (schwartzTensor (reflectedTest axis u (fn i)) (gn i))) F
    (𝓝 (∑ m : Fin k → Paper.Field,
    (∏ j, R.coeff axis (a j.rev) (m j)) *
      S (k+l) (Fin.append m b) (schwartzTensor (reflectedTest axis u f) g)))
  apply tendsto_finsetSum
  intro m hm
  have hr : Tendsto (fun i => reflectedTest axis u (fn i)) F (𝓝 (reflectedTest axis u f)) :=
    (reflectedTest_continuous axis u).continuousAt.tendsto.comp hf
  exact tendsto_const_nhds.mul ((S (k+l) (Fin.append m b)).continuous.continuousAt.tendsto.comp
    (schwartzTensor_tendsto hr hg))

#print axioms productSchwartz_seminorm_le
#print axioms productBound_continuous
#print axioms productSchwartz_tendsto
#print axioms schwartzTensor_tendsto
#print axioms reflectedTest_continuous
#print axioms sourceGram_tendsto
end
end Step18.Canonical
