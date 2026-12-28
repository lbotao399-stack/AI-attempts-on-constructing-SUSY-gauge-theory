import XuGap.MeasureSum

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Momentum→H→L[ℂ] H} {E : ℝ} (a : RegularBand A) (b : TransferBand E A)

def actualOrbitMean (f : 𝓢(Momentum,ℂ)) (A : Momentum→H→L[ℂ] H) :=
  ∫ x, f x • A x

include a b in
theorem actualOrbitMean_exchange (g f : 𝓢(Momentum,ℂ)) (τ : ℝ) :
    (∫ x, f x • shellRead g τ (fun y=>A (x+y))) =
      shellRead g τ (fun y=>b.shift y (actualOrbitMean f A)) := by
  obtain ⟨M,hM⟩ := a.bdd
  let F (x y : Momentum) := f x • inverseKernel g y • A (x+shellShift τ y)
  have hc : Continuous (Function.uncurry F) :=
    (f.continuous.comp continuous_fst).smul (((inverseKernel g).continuous.comp continuous_snd).smul
      (a.cont.comp (continuous_fst.add ((shellShift_cont τ).comp continuous_snd))))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((f.integrable.norm.mul_prod (inverseKernel g).integrable.norm).mul_const M).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖f p.1 • (inverseKernel g p.2 • A (p.1+shellShift τ p.2))‖ ≤ _
    calc
      _ = ‖f p.1‖ * ‖inverseKernel g p.2 • A (p.1+shellShift τ p.2)‖ :=
        norm_smul (f p.1) (inverseKernel g p.2 • A (p.1+shellShift τ p.2))
      _ = ‖f p.1‖ * (‖inverseKernel g p.2‖ * ‖A (p.1+shellShift τ p.2)‖) :=
        congrArg (fun t:ℝ=>‖f p.1‖*t) (norm_smul (inverseKernel g p.2) (A (p.1+shellShift τ p.2)))
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg (inverseKernel g p.2))) (norm_nonneg (f p.1))).trans_eq (by ring)
  have h := integral_integral_swap hi
  unfold F at h
  unfold shellRead
  simp_rw [← integral_smul] at h ⊢
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have hmean := smear_integrable volume f a.cont hM
  have heq : (∫ x, f x • A (x+shellShift τ y)) =
      b.shift (shellShift τ y) (actualOrbitMean f A) := by
    unfold actualOrbitMean
    rw [← (b.shift _).integral_comp_comm hmean]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul,b.cov,add_comm]
  calc
    (∫ x, f x • inverseKernel g y • A (x+shellShift τ y)) =
        inverseKernel g y • (∫ x, f x • A (x+shellShift τ y)) := by
          rw [← integral_smul]
          apply integral_congr_ae
          filter_upwards with x
          exact smul_comm _ _ _
    _ = _ := by rw [heq]

include a b in
theorem actualOrbitMean_shell_bound (g f : 𝓢(Momentum,ℂ)) (τ : ℝ) :
    ‖∫ x, f x • shellRead g τ (fun y=>A (x+y))‖≤shellCost g * ‖actualOrbitMean f A‖ := by
  rw [actualOrbitMean_exchange a b]
  refine shellRead_norm g τ (fun y=> ?_)
  exact ((b.shift y).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (b.norm y))

include a b in
theorem actualShell_excludes_ofMeans (g : 𝓢(Momentum,ℂ)) (τ : ℝ)
    (f : ℕ→𝓢(Momentum,ℂ)) (hMass : ∀ n, (∫ x, f n x) = (1:ℂ))
    (hL1 : ∀ n, (∫ x, ‖f n x‖)=1)
    (hZero : Tendsto (fun n=>actualOrbitMean (f n) A) atTop (𝓝 0))
    (u v : H) :
    ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>A (x+y)) v⟫_ℂ) := by
  let U (x : Momentum) := shellRead g τ (fun y=>A (x+y))
  have hU (x : Momentum) : U x=b.shift x (shellRead g τ A) := b.translate a g τ x
  have hcont : Continuous U := by
    obtain ⟨M,hM⟩ := a.bdd
    have he : ∀ y, Continuous (fun x => inverseKernel g y • A (x+shellShift τ y)) :=
      fun y => continuous_const.smul (a.cont.comp (continuous_id.add continuous_const))
    refine continuous_of_dominated (fun x=>((a.shift x).integrable (inverseKernel g) τ).aestronglyMeasurable)
      (fun x=> ?_) ((inverseKernel g).integrable.norm.mul_const M) (Eventually.of_forall he)
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hb (x : Momentum) : ‖U x‖≤‖shellRead g τ A‖ :=
    (congrArg norm (hU x)).trans_le (((b.shift x).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (b.norm x)))
  let L := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  have hmean (n : ℕ) : (∫ x, f n x * ⟪u,U x v⟫_ℂ) =
      L (∫ x, f n x • U x) := by
    rw [← L.integral_comp_comm (smear_integrable volume (f n) hcont hb)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    rfl
  have hz : Tendsto (fun n=>∫ x, f n x * ⟪u,U x v⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (g:=fun n=>‖L‖*(shellCost g*‖actualOrbitMean (f n) A‖)) (fun _=>norm_nonneg _) (fun n=> ?_) ?_
    · rw [hmean]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (actualOrbitMean_shell_bound a b g (f n) τ) (norm_nonneg _))
    · simpa using (hZero.norm.const_mul (shellCost g)).const_mul ‖L‖
  intro z M hM
  have hj (n : ℕ) : ‖(∫ x, f n x * ⟪u,U x v⟫_ℂ)-z‖≤M := by
    have hi := smear_integrable volume (f n) (continuous_const.inner (hcont.clm_apply continuous_const))
      (fun x=> (norm_inner_le_norm (𝕜:=ℂ) u (U x v)).trans (mul_le_mul_of_nonneg_left
        ((U x).le_of_opNorm_le (hb x) v) (norm_nonneg u)))
    change Integrable (fun x=>f n x * ⟪u,U x v⟫_ℂ) at hi
    rw [← one_mul z,← hMass n,← integral_mul_const,← integral_sub hi ((f n).integrable.mul_const z)]
    simp_rw [← mul_sub]
    have he := convolution_L1 volume _ (f n).integrable hM
    simpa only [hL1 n,one_mul] using he
  have ht := (hz.sub_const z).norm
  simpa only [zero_sub,norm_neg] using le_of_tendsto ht (Eventually.of_forall hj)

#print axioms XuGap.actualOrbitMean_exchange
#print axioms XuGap.actualOrbitMean_shell_bound
#print axioms XuGap.actualShell_excludes_ofMeans
end XuGap