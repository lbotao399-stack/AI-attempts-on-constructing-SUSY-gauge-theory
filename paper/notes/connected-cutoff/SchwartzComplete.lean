import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Completeness in the actual topology of Schwartz tests. We take
uniform limits of derivatives first, then pass the weighted bounds
to those limits. No field norm bound is assumed. -/
namespace Paper
open Filter
open scoped SchwartzMap ContDiff Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem schwartz_sub_fun (u v : 𝓢(E,ℂ)) : ⇑(u-v) = (⇑u - ⇑v) := rfl

private theorem schwartz_cauchy_bound {u : ℕ → 𝓢(E,ℂ)} (hu : CauchySeq u)
    (k n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖ < ε := by
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero,tendsto_comap_iff] at hu
  obtain ⟨M,hM⟩ := (schwartz_withSeminorms ℂ E ℂ).tendsto_nhds_atTop _ _ |>.mp hu (k,n) ε hε
  refine ⟨max M.1 M.2,fun i hi j hj x => ?_⟩
  have h := hM (j,i) ⟨le_trans (le_max_left _ _) hj,le_trans (le_max_right _ _) hi⟩
  simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,sub_zero] at h
  have ht := (SchwartzMap.le_seminorm ℂ k n (u i - u j) x).trans_lt h
  rw [schwartz_sub_fun,iteratedFDeriv_sub (i:=n) ((u i).smooth n)
    ((u j).smooth n),Pi.sub_apply] at ht
  exact ht

private theorem schwartz_uniform_count :
    (uniformity 𝓢(E,ℂ)).IsCountablyGenerated := by
  rw [uniformity_eq_comap_nhds_zero]
  infer_instance

theorem schwartz_complete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace 𝓢(E,ℂ) := by
  letI := schwartz_uniform_count (E:=E)
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (n : ℕ) (x : E) : CauchySeq (fun i => iteratedFDeriv ℝ n (u i) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := schwartz_cauchy_bound hu 0 n ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    simpa only [dist_eq_norm,pow_zero,one_mul] using hN i hi j hj x
  choose g hg using fun n x => cauchySeq_tendsto_of_complete (hc n x)
  have hclose (k n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - g n x‖ ≤ ε := by
    obtain ⟨N,hN⟩ := schwartz_cauchy_bound hu k n ε hε
    filter_upwards [eventually_ge_atTop N] with i hi x
    apply le_of_tendsto ((tendsto_const_nhds (x:=‖x‖^k)).mul
      (((tendsto_const_nhds (x:=iteratedFDeriv ℝ n (u i) x)).sub (hg n x)).norm))
    exact (eventually_ge_atTop N).mono fun j hj => (hN i hi j hj x).le
  have huni (n : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (g n) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hclose 0 n (ε/2) (half_pos hε)] with i hi x
    rw [dist_comm,dist_eq_norm]
    simpa only [pow_zero,one_mul] using (hi x).trans_lt (half_lt_self hε)
  have hd (n : ℕ) (x : E) : HasFDerivAt (g n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ (g (n+1) x)) x := by
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ
    refine hasFDerivAt_of_tendstoUniformly (f:=fun i => iteratedFDeriv ℝ n (u i))
      (C.isometry.uniformContinuous.comp_tendstoUniformly (huni (n+1))) ?_ (hg n) x
    intro i y
    have hf := ((u i).smooth (n+1)).differentiable_iteratedFDeriv (m:=n) (by exact_mod_cast Nat.lt_succ_self n) y
    rw [← fderiv_iteratedFDeriv]
    exact hf.hasFDerivAt
  let f := (continuousMultilinearCurryFin0 ℝ E ℂ) ∘ g 0
  have he (n : ℕ) : iteratedFDeriv ℝ n f = g n := by
    induction n with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      ext x
      simp [f]
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply,(hd n x).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  have hs : ContDiff ℝ ∞ f := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [he]
    exact fun x => (hd n x).differentiableAt
  have hb (k n : ℕ) : ∃ A : ℝ, ∀ x : E, ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖ ≤ A := by
    obtain ⟨i,hi⟩ := (hclose k n 1 one_pos).exists
    refine ⟨SchwartzMap.seminorm ℂ k n (u i) + 1,fun x => ?_⟩
    rw [he]
    refine le_trans ?_ (add_le_add (SchwartzMap.le_seminorm ℂ k n (u i) x) (hi x))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub _ _) (by positivity)
  let v : 𝓢(E,ℂ) := ⟨f,hs,hb⟩
  refine ⟨v,(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds u v |>.mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  filter_upwards [hclose k n (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n (u i-v) (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  rw [schwartz_sub_fun,iteratedFDeriv_sub (i:=n) ((u i).smooth n)
    (v.smooth n),Pi.sub_apply]
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n f x‖ ≤ _
  rw [he]
  exact hi x

theorem schwartz_barrelled (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BarrelledSpace ℂ 𝓢(E,ℂ) := by
  letI := schwartz_uniform_count (E:=E)
  letI := schwartz_complete E
  infer_instance

end
end Paper
