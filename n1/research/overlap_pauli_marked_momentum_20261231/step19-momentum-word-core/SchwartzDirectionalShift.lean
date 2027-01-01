import SchwartzTranslationContinuity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Differentiability of the literal translated joint Schwartz test:
the quotient converges in every weighted derivative seminorm, not
only pointwise or weakly on a fixed Gram row. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped SchwartzMap Topology ContDiff
open Filter Set LineDeriv
namespace Step19Prep.WordMomentum
open Step18.Canonical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lineDeriv_comm (v w : E) (f : 𝓢(E,ℂ)) :
    ∂_{v} (∂_{w} f) = ∂_{w} (∂_{v} f) := by
  ext x
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((f.smooth 2).fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have hsym := (f.smooth 2).contDiffAt (x:=x) |>.isSymmSndFDerivAt (by simp)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y=>fderiv ℝ f y w) x v =
    fderiv ℝ (fun y=>fderiv ℝ f y v) x w
  rw [fderiv_clm_apply (hd x) (differentiableAt_const w),
    fderiv_clm_apply (hd x) (differentiableAt_const v)]
  simpa using hsym.eq v w

theorem iteratedLineDeriv_comm {n : ℕ} (v : E) (m : Fin n→E) (f : 𝓢(E,ℂ)) :
    ∂^{m} (∂_{v} f) = ∂_{v} (∂^{m} f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left,iteratedLineDerivOp_succ_left,
      ih (Fin.tail m),lineDeriv_comm]

/-- Derivative in a constant direction commutes with every full
multilinear derivative, by the actual smooth mixed-partial identity. -/
theorem iteratedFDeriv_lineDeriv (n : ℕ) (v : E) (f : 𝓢(E,ℂ)) (x : E) :
    iteratedFDeriv ℝ n (⇑(∂_{v} f : 𝓢(E,ℂ))) x = fderiv ℝ (iteratedFDeriv ℝ n f) x v := by
  ext m
  rw [←SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,iteratedLineDeriv_comm,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [←fderiv_continuousMultilinear_apply_const_apply]
  · congr 2
    funext y
    exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  · exact (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n) x

/-- Use the already checked weighted first-difference estimate on the
actual directional derivative Schwartz profile; this is the exact
second-order remainder bound needed for a strong plant derivative. -/
theorem weighted_line_derivative_difference (r n : ℕ) (v : E) (f : 𝓢(E,ℂ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (x a : E), ‖a‖≤1 →
      ‖x‖^r * ‖fderiv ℝ (iteratedFDeriv ℝ n f) (x-a) v -
        fderiv ℝ (iteratedFDeriv ℝ n f) x v‖ ≤ C*‖a‖ := by
  let g := (∂_{v} f : 𝓢(E,ℂ))
  let C := 2^r * ((Finset.Iic (r,n+1)).sup (fun m=>SchwartzMap.seminorm ℂ m.1 m.2)) g
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro x a ha
  have he := compSubConst_seminorm_difference r n g a ha
  have hpoint := (SchwartzMap.compSubConstCLM ℂ a g-g).le_seminorm ℂ r n x
  have hg : ContDiff ℝ (n:ℕ∞) (fun z : E=>g (z-a)) :=
    (SchwartzMap.compSubConstCLM ℂ a g).smooth n
  change ‖x‖^r * ‖iteratedFDeriv ℝ n ((fun z=>g (z-a))-(g:E→ℂ)) x‖ ≤ _ at hpoint
  rw [iteratedFDeriv_sub hg (g.smooth n),Pi.sub_apply,iteratedFDeriv_comp_sub] at hpoint
  simp only [g,iteratedFDeriv_lineDeriv] at hpoint
  exact hpoint.trans he

theorem translate_remainder_seminorm (r n : ℕ) (v : E) (f : 𝓢(E,ℂ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, ‖t‖*‖v‖≤1 →
      SchwartzMap.seminorm ℂ r n (SchwartzMap.compSubConstCLM ℂ (t • v) f-f+
        (t:ℂ) • ∂_{v} f) ≤ C*‖t‖^2 := by
  obtain ⟨C,hC,hbound⟩ := weighted_line_derivative_difference r n v f
  refine ⟨C*‖v‖,mul_nonneg hC (norm_nonneg _),?_⟩
  intro t ht
  apply SchwartzMap.seminorm_le_bound
  · positivity
  intro x
  let g := iteratedFDeriv ℝ n f
  let A := ‖x‖^r
  have hA : 0≤A := by dsimp [A]; positivity
  have hd : Differentiable ℝ g :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
  let path := fun s : ℝ=>A • g (x-s • v)
  let derivPath := fun s : ℝ=>-(A • fderiv ℝ g (x-s • v) v)
  have hh (s : ℝ) : HasDerivAt path (derivPath s) s := by
    have hv : HasDerivAt (fun s : ℝ=> x-s • v) (-v) s := by
      have h := (hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const v)
      change HasDerivAt (fun s=>x-id s • v) (0-(1:ℝ) • v) s at h
      simpa only [id_eq,one_smul,zero_sub] using h
    have hh' := (hd (x-s • v)).hasFDerivAt.comp_hasDerivAt s hv
    have h := hh'.const_smul A
    change HasDerivAt (fun s=>A • g (x-s • v)) (A • fderiv ℝ g (x-s • v) (-v)) s at h
    simpa only [path,derivPath,map_neg,smul_neg] using h
  have hb (s : ℝ) (hs : s∈Metric.closedBall (0:ℝ) ‖t‖) :
      ‖derivPath s-derivPath 0‖ ≤ C*‖v‖*‖t‖ := by
    have hst : ‖s‖≤‖t‖ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hs
    have ha : ‖s • v‖≤1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hst (norm_nonneg _)).trans ht
    have h := hbound x (s • v) ha
    have e : derivPath s-derivPath 0=
        -(A • (fderiv ℝ g (x-s • v) v-fderiv ℝ g x v)) := by
      simp only [derivPath,zero_smul,sub_zero,smul_sub]
      abel
    rw [e,norm_neg,norm_smul,Real.norm_of_nonneg hA]
    calc
      _ ≤ C*‖s • v‖ := h
      _ ≤ _ := by
        rw [norm_smul]
        calc
          C*(‖s‖*‖v‖)=(C*‖v‖)*‖s‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hst (mul_nonneg hC (norm_nonneg _))
  have hball : t∈Metric.closedBall (0:ℝ) ‖t‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  have hzero : (0:ℝ)∈Metric.closedBall (0:ℝ) ‖t‖ := Metric.mem_closedBall_self (norm_nonneg _)
  let rem := fun s : ℝ=>path s-s • derivPath 0
  have hrem (s : ℝ) : HasDerivAt rem (derivPath s-derivPath 0) s := by
    have h := (hh s).sub ((hasDerivAt_id s).smul_const (derivPath 0))
    change HasDerivAt (fun r=>path r-id r • derivPath 0) (derivPath s-(1:ℝ) • derivPath 0) s at h
    simpa only [rem,id_eq,one_smul] using h
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _=>(hrem s).hasDerivWithinAt) hb (convex_closedBall (0:ℝ) ‖t‖) hzero hball
  have hm : ‖path t-path 0-t • derivPath 0‖≤C*‖v‖*‖t‖^2 := by
    have he : rem t-rem 0=path t-path 0-t • derivPath 0 := by
      simp only [rem,zero_smul,sub_zero]; abel
    rw [he] at hmv
    simpa [pow_two,mul_assoc] using hmv
  have hm' : A * ‖g (x-t • v)-g x+t • fderiv ℝ g x v‖≤C*‖v‖*‖t‖^2 := by
    have he : path t-path 0-t • derivPath 0 =
        A • (g (x-t • v)-g x+t • fderiv ℝ g x v) := by
      simp only [path,derivPath,zero_smul,sub_zero,smul_neg,sub_neg_eq_add,smul_add,smul_sub]
      rw [smul_comm t A]
    rw [he,norm_smul,Real.norm_of_nonneg hA] at hm
    exact hm
  let T := SchwartzMap.compSubConstCLM ℂ (t • v) f
  let L := (∂_{v} f : 𝓢(E,ℂ))
  change A*‖iteratedFDeriv ℝ n ((T-f+(t:ℂ) • L : 𝓢(E,ℂ)):E→ℂ) x‖≤_
  change A*‖iteratedFDeriv ℝ n (((T:E→ℂ)-(f:E→ℂ))+(t:ℂ) • (L:E→ℂ)) x‖≤_
  have hT : ContDiff ℝ (n:ℕ∞) ((T:E→ℂ)-(f:E→ℂ)) := (T.smooth n).sub (f.smooth n)
  have hL : ContDiff ℝ (n:ℕ∞) ((t:ℂ) • (L:E→ℂ)) := by
    change ContDiff ℝ (n:ℕ∞) (fun y=> (t:ℂ) • L y)
    exact (L.smooth n).const_smul _
  rw [iteratedFDeriv_add hT hL,
    Pi.add_apply,iteratedFDeriv_sub (T.smooth n) (f.smooth n),Pi.sub_apply,
    iteratedFDeriv_const_smul_apply (L.smooth n).contDiffAt]
  change A*‖iteratedFDeriv ℝ n (fun z=>f (z-t • v)) x-g x+(t:ℂ) • iteratedFDeriv ℝ n L x‖≤_
  rw [iteratedFDeriv_comp_sub]
  simp only [L,iteratedFDeriv_lineDeriv]
  exact hm'

theorem translate_slope_tendsto (v : E) (f : 𝓢(E,ℂ)) :
    Tendsto (fun t : ℝ=>(t:ℂ)⁻¹ • (SchwartzMap.compSubConstCLM ℂ (t • v) f-f))
      (𝓝[≠] 0) (𝓝 (-∂_{v} f)) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨r,n⟩ ε hε
  obtain ⟨C,hC,hbound⟩ := translate_remainder_seminorm r n v f
  have h0 : Tendsto (fun t:ℝ=>‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have h1 : Tendsto (fun t:ℝ=>‖t‖*‖v‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using h0.mul (tendsto_const_nhds (x:=‖v‖))
  have h2 : Tendsto (fun t:ℝ=>C*‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul h0
  filter_upwards [h1.eventually_lt_const (by norm_num : (0:ℝ)<1),
    h2.eventually_lt_const hε,self_mem_nhdsWithin] with t ht hεt ht0
  have hne : t≠0 := ht0
  have hne' : (t:ℂ)≠0 := by exact_mod_cast hne
  let T := SchwartzMap.compSubConstCLM ℂ (t • v) f-f
  let L := (∂_{v} f : 𝓢(E,ℂ))
  have he : (t:ℂ)⁻¹ • T-(-L)=(t:ℂ)⁻¹ • (T+(t:ℂ) • L) := by
    rw [smul_add,smul_smul,inv_mul_cancel₀ hne',one_smul,sub_neg_eq_add]
  change SchwartzMap.seminorm ℂ r n ((t:ℂ)⁻¹ • T-(-L))<ε
  rw [he,map_smul_eq_mul,norm_inv,Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹*(C*‖t‖^2) := mul_le_mul_of_nonneg_left (hbound t ht.le) (by positivity)
    _ = C*‖t‖ := by
      field_simp [norm_ne_zero_iff.mpr hne]
    _ < ε := hεt

end Step19Prep.WordMomentum
