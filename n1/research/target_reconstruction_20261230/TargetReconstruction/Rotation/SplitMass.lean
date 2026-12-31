import TargetReconstruction.Rotation.SplitOrder

/-! Removing the atom at zero from a point spectral representation. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


def ray (t : ℝ) := t • axis 3

@[simp] lemma ray_time (t : ℝ) : ray t 3 = t := by simp [ray]

def mass (f : Space → ℂ) := limUnder atTop (fun t => f (ray t))

private lemma norm_weight (x q : Space) :
    ‖weight 3 (x 3) x q‖ = Real.exp (-(x 3 * q 3)) := by
  simp [weight, Complex.norm_exp]

private lemma weight_ray (t : ℝ) (q : Space) :
    weight 3 t (ray t) q = (Real.exp (-(t * q 3)) : ℂ) := by
  have h : ∑ i ∈ Finset.univ.erase (3 : Fin 4), ray t i * q i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [ray,axis, (Finset.mem_erase.mp hi).1]
  simp [weight,h]

private lemma tip {q : Space} (h : q ∈ ConeAt 3) (e : q 3 = 0) : q = 0 := by
  ext i
  by_cases hi : i = 3
  · simp [hi,e]
  have u := Finset.single_le_sum (f := fun j => q j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  simp only [PiLp.zero_apply]
  nlinarith [u.trans h.2]

variable {f : Space → ℂ}

lemma HasRep.limit_bound (hf : HasRep f) :
    Tendsto (fun t => f (ray t)) atTop (𝓝 (mass f)) ∧ 0 ≤ (mass f).re ∧
    ∀ a : Space, 0 ≤ a 3 → ‖f a - mass f‖ ≤ (f (ray (a 3)) - mass f).re := by
  classical
  obtain ⟨m,hm,hs,h⟩ := hf
  have ae : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hs
  let z : Space → ℂ := fun q => if q = 0 then 1 else 0
  have mz : Integrable z m := by
    have hz : z = Set.indicator {0} (fun _ => (1:ℂ)) := by ext; simp [z,Set.indicator]
    rw [hz]
    exact (integrable_const _).indicator (measurableSet_singleton _)
  have cont (a : Space) : Continuous (weight 3 (a 3) a) := by unfold weight; fun_prop
  have bd (a : Space) (ha : 0 ≤ a 3) : ∀ᵐ q ∂m, ‖weight 3 (a 3) a q‖ ≤ 1 := by
    filter_upwards [ae] with q hq
    rw [norm_weight, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ha hq.1)
  have it (a : Space) (ha : 0 ≤ a 3) : Integrable (weight 3 (a 3) a) m :=
    (integrable_const (1:ℝ)).mono' (cont a).aestronglyMeasurable (bd a ha)
  have l : Tendsto (fun t => f (ray t)) atTop (𝓝 (∫ q, z q ∂m)) := by
    have u := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := atTop)
      (F := fun t => weight 3 (ray t 3) (ray t)) (f := z) (fun _ => 1)
      (Eventually.of_forall fun t => (cont _).aestronglyMeasurable)
      ((eventually_ge_atTop 0).mono fun t ht => bd (ray t) (by simpa))
      (integrable_const _) (by
        filter_upwards [ae] with q hq
        by_cases e : q = 0
        · simp [e,z,weight]
        simp only [z, if_neg e]
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [ray_time,weight_ray,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const (hq.1.lt_of_ne (fun a => e (tip hq a.symm)))))
    exact u.congr' ((eventually_ge_atTop 0).mono fun t ht => (h _ (by simpa)).symm)
  rw [show mass f = _ from l.limUnder_eq]
  refine ⟨l,?_,fun a ha => ?_⟩
  · change 0 ≤ RCLike.re (∫ q, z q ∂m)
    rw [← integral_re mz]
    apply integral_nonneg
    intro q
    simp [z]; split <;> simp
  · have hr : 0 ≤ ray (a 3) 3 := by simpa
    rw [h a ha,h _ hr, ← integral_sub (it a ha) mz, ← integral_sub (it _ hr) mz]
    apply (norm_integral_le_integral_norm _).trans
    change _ ≤ RCLike.re (∫ q, _ ∂m : ℂ)
    erw [← integral_re ((it _ hr).sub mz)]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with q
    change ‖weight 3 (a 3) a q - z q‖ = (weight 3 (ray (a 3) 3) (ray (a 3)) q - z q).re
    by_cases e : q = 0
    · simp [e,z,weight]
    · simp only [z,if_neg e,sub_zero,norm_weight]; rw [ray_time,weight_ray,ofReal_re]

lemma HasRep.bounded (hf : HasRep f) : ∃ B, ∀ a : Space, 0 ≤ a 3 → ‖f a‖ ≤ B := by
  obtain ⟨m,hm,hs,h⟩ := hf
  refine ⟨1 * m.real Set.univ, fun a ha => ?_⟩
  rw [h a ha]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [show ∀ᵐ q ∂m, q ∈ ConeAt 3 from ae_iff.mpr hs] with q hq
  rw [norm_weight, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ha hq.1)

end
end TargetReconstruction.Rotation.Split
