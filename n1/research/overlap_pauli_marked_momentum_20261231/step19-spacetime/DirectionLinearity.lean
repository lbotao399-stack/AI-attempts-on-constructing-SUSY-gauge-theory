import CommonMomentumDomain

/-! All real directions on the same common coordinate-derivative domain.
Handles the product derivative using strong continuity and uniform isometry,
not an unjustified derivative of operator-valued maps in operator norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra
open Filter Set Step18.Canonical Step19Prep.Actual Paper.CanonicalOS
namespace Step19Prep.Spacetime
variable {u : ℝ} {K : HalfWord 3 u→HalfWord 3 u→ℂ}
  {S : YM.Kernel.Gram K} {h : CorrelationInput 3 u K}
  (F : TranslationFlow S h.translations)

theorem direction_tendsto_moved (d : Paper.Space) {f : ℝ→S.H} {v : S.H}
    (hf : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 v)) :
    Tendsto (fun t=>directionFlow F d t (f t)) (𝓝[≠] (0:ℝ)) (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h1 := Metric.tendsto_nhds.1 hf (ε/2) (by positivity)
  have h2t := (orbit_continuous F d v).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)) (a:=0))
  rw [orbit_zero] at h2t
  have h2 := Metric.tendsto_nhds.1 h2t (ε/2) (by positivity)
  filter_upwards [h1,h2] with t ht hs
  have he : dist (directionFlow F d t (f t)) (directionFlow F d t v)=dist (f t) v := by
    simp only [dist_eq_norm,←map_sub,directionFlow,translation_isometry]
  have htri := dist_triangle (directionFlow F d t (f t)) (directionFlow F d t v) v
  rw [he] at htri
  change dist (directionFlow F d t v) v<ε/2 at hs
  linarith

theorem orbit_add_direction (d e : Paper.Space) (x : S.H) (t : ℝ) :
    orbit F (d+e) x t=directionFlow F d t (orbit F e x t) := by
  rw [orbit,directionFlow,smul_add,translation_add,mul_apply_eq_comp]
  rfl

theorem orbit_derivative_add_direction (d e : Paper.Space) (x p q : S.H)
    (hd : HasDerivAt (orbit F d x) p 0)
    (he : HasDerivAt (orbit F e x) q 0) :
    HasDerivAt (orbit F (d+e) x) (p+q) 0 := by
  have hdp : Tendsto (fun t:ℝ=>t⁻¹ • (orbit F d x t-x)) (𝓝[≠] 0) (𝓝 p) := by
    simpa only [zero_add,orbit_zero] using hd.tendsto_slope_zero
  have heq : Tendsto (fun t:ℝ=>t⁻¹ • (orbit F e x t-x)) (𝓝[≠] 0) (𝓝 q) := by
    simpa only [zero_add,orbit_zero] using he.tendsto_slope_zero
  have hm := direction_tendsto_moved F d heq
  have hsum := hm.add hdp
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simp only [zero_add,orbit_zero]
  have hfun : (fun t:ℝ=>directionFlow F d t (t⁻¹ • (orbit F e x t-x))+
      t⁻¹ • (orbit F d x t-x))=(fun t:ℝ=>t⁻¹ • (orbit F (d+e) x t-x)) := by
    funext t
    rw [(directionFlow F d t).map_smul_of_tower,map_sub,←smul_add,orbit_add_direction]
    congr 1
    change directionFlow F d t (orbit F e x t)-directionFlow F d t x+
      (directionFlow F d t x-x)=directionFlow F d t (orbit F e x t)-x
    abel
  rw [←hfun]
  exact (by simpa only [add_comm q p] using hsum)

theorem orbit_derivative_smul_direction (d : Paper.Space) (c : ℝ) (x p : S.H)
    (hd : HasDerivAt (orbit F d x) p 0) :
    HasDerivAt (orbit F (c • d) x) (c • p) 0 := by
  have hd' : HasDerivAt (orbit F d x) p (id (0:ℝ)*c) := by simpa using hd
  have hh := hd'.scomp 0 ((hasDerivAt_id (0:ℝ)).mul_const c)
  have he : (fun t:ℝ=>orbit F d x (t*c))=orbit F (c • d) x := funext fun t=>by
    simp only [orbit,directionFlow,smul_smul]
  change HasDerivAt (fun t=>orbit F d x (t*c)) (((1:ℝ)*c) • p) 0 at hh
  rw [he,one_mul] at hh
  exact hh

theorem coordinate_decomp (d : Paper.Space) : (∑ μ : Fin 4,d μ • coordinate μ)=d := by
  ext i
  simp [coordinate,Pi.single_apply,mul_ite]

theorem all_direction_derivatives (x : commonDomain F) (d : Paper.Space) :
    HasDerivAt (orbit F d (x:S.H))
      (∑ μ : Fin 4,d μ • deriv (orbit F (coordinate μ) (x:S.H)) 0) 0 := by
  let v : Fin 4→S.H := fun μ=>deriv (orbit F (coordinate μ) (x:S.H)) 0
  have hv (μ : Fin 4) : HasDerivAt (orbit F (coordinate μ) (x:S.H)) (v μ) 0 :=
    strong_direction_derivative F (coordinate μ) ⟨x,(commonDomain_mem F _).mp x.property μ⟩
  have hsum (s : Finset (Fin 4)) :
      HasDerivAt (orbit F (∑ μ∈s,d μ • coordinate μ) (x:S.H))
        (∑ μ∈s,d μ • v μ) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have he : orbit F 0 (x:S.H)=fun _ : ℝ => (x:S.H) := funext fun t=>by
        simp [orbit,directionFlow,translation_zero]
      rw [he]
      exact hasDerivAt_const _ _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact orbit_derivative_add_direction F _ _ _ _ _
        (orbit_derivative_smul_direction F _ _ _ _ (hv i)) ih
  have hh := hsum Finset.univ
  rw [coordinate_decomp] at hh
  exact hh

theorem all_directionDomain_mem (x : commonDomain F) (d : Paper.Space) :
    (x:S.H)∈directionDomain F d := ⟨_,all_direction_derivatives F x d⟩

/-- Exact linearity of the literal target directional momenta on the same
dense translation-invariant domain. Every coordinate momentum and the
energy have already been realized, not postulated. -/
theorem all_momentum_linear (x : commonDomain F) (d : Paper.Space) :
    momentum F d ⟨x,all_directionDomain_mem F x d⟩=
      ∑ μ : Fin 4,d μ • momentum F (coordinate μ) ⟨x,(commonDomain_mem F _).mp x.property μ⟩ := by
  rw [momentum_apply,(all_direction_derivatives F x d).deriv,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [momentum_apply,smul_comm]


/-- Operator equality, not just equality of quadratic forms on a core:
the literal time-direction momentum is the previously constructed H. -/
theorem momentum_time_eq_generator : momentum F (coordinate 3)=Step19Prep.Generator.generator F := by
  have hdom : (momentum F (coordinate 3)).domain=(Step19Prep.Generator.generator F).domain :=
    time_domain_eq F
  apply le_antisymm
  · constructor
    · rw [hdom]
    · intro x y hxy
      obtain ⟨z,hz,hP⟩ := time_momentum_exact F x
      have he : z=y := Subtype.ext (hz.trans hxy)
      exact hP.symm.trans (congrArg (Step19Prep.Generator.generator F) he)
  · constructor
    · rw [hdom]
    · intro x y hxy
      obtain ⟨z,hz,hP⟩ := time_momentum_exact F y
      have he : z=x := Subtype.ext (hz.trans hxy.symm)
      rw [he] at hP
      exact hP

end Step19Prep.Spacetime
