import XuGap.MagneticLandauCore947
namespace XuGap.MagneticSmoothWeakPairing947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticLandauCore947

/-- Ordinary integration by parts supplies the actual maximal weak pairing
for a C¹ real-line residue profile. Only compactly supported C¹ tests
occur; neither an arbitrary graph-density claim nor an asymptotic
boundary condition is assumed. -/
theorem smooth_weak_pairing (a:ℝ) (f f':ℝ→ℂ)
    (hf:∀ x, HasDerivAt f (f' x) x) (hfc':Continuous f')
    (hU:MemLp f 2 volume)
    (hH:MemLp (fun x=>f' x+(a*x) • f x) 2 volume)
    (v:core) :
    ⟪adjLinear a v,hU.toLp f⟫_ℂ =
      ⟪evalCore v,hH.toLp (fun x=>f' x+(a*x) • f x)⟫_ℂ := by
  have hfc:Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  let G : ℝ→ℂ := fun x=>star (v.1 x)*f x
  let dG : ℝ→ℂ := fun x=>star (deriv v.1 x)*f x+star (v.1 x)*f' x
  have hGd (x:ℝ) : HasDerivAt G (dG x) x := by
    have hc := ((Complex.conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt x
      ((v.2.1.differentiable (by norm_num) x).hasDerivAt))
    exact hc.mul (hf x)
  have hGc : Continuous G := (continuous_star.comp v.2.1.continuous).mul hfc
  have hGsc : HasCompactSupport G := (v.2.2.comp_left (g := star) (star_zero ℂ)).mul_right
  have hGdc : Continuous dG :=
    ((continuous_star.comp ((contDiff_one_iff_deriv.mp v.2.1).2)).mul hfc).add
      ((continuous_star.comp v.2.1.continuous).mul hfc')
  have hGdsc : HasCompactSupport dG := by
    have he : deriv G=dG := funext (fun x=>(hGd x).deriv)
    rw [←he]
    exact hGsc.deriv
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hGd
    (hGdc.integrable_of_hasCompactSupport hGdsc) (hGc.integrable_of_hasCompactSupport hGsc)
  let B : ℝ→ℂ := fun x=>star (adjCore a v x)*f x
  let C : ℝ→ℂ := fun x=>star (v.1 x)*(f' x+(a*x) • f x)
  have hBi : Integrable B := ((continuous_star.comp (adjCore_continuous a v)).mul hfc).integrable_of_hasCompactSupport
    ((adjCore_support a v).comp_left (g:=star) (star_zero ℂ) |>.mul_right)
  have hCi : Integrable C := ((continuous_star.comp v.2.1.continuous).mul
    (hfc'.add ((continuous_const.mul continuous_id).smul hfc))).integrable_of_hasCompactSupport
      ((v.2.2.comp_left (g:=star) (star_zero ℂ)).mul_right)
  have he : C-B=dG := by
    funext x
    unfold C B dG adjCore
    simp only [Pi.sub_apply,star_add,star_neg,Complex.real_smul,star_mul,Complex.star_def,
      Complex.conj_ofReal]
    ring
  have hz' : (∫ x,C x)-(∫ x,B x)=0 := by
    rw [←integral_sub hCi hBi]
    change ∫ x,(C-B) x=0
    rw [he]
    exact hz
  rw [L2.inner_def,L2.inner_def]
  have hleft : (∫ x, ⟪(adjLinear a v) x,(hU.toLp f) x⟫_ℂ) = ∫ x,B x := by
    apply integral_congr_ae
    have hv : (fun x=>(adjLinear a v) x) =ᶠ[ae volume] adjCore a v :=
      MemLp.coeFn_toLp ((adjCore_continuous a v).memLp_of_hasCompactSupport (adjCore_support a v))
    filter_upwards [hv,hU.coeFn_toLp] with x hx hy
    rw [hx,hy,RCLike.inner_apply']
    rfl
  have hright : (∫ x, ⟪(evalCore v) x,(hH.toLp (fun x=>f' x+(a*x) • f x)) x⟫_ℂ) = ∫ x,C x := by
    apply integral_congr_ae
    have hv : (fun x=>(evalCore v) x) =ᶠ[ae volume] v.1 :=
      MemLp.coeFn_toLp (v.2.1.continuous.memLp_of_hasCompactSupport v.2.2)
    filter_upwards [hv,hH.coeFn_toLp] with x hx hy
    rw [hx,hy,RCLike.inner_apply']
    rfl
  rw [hleft,hright]
  exact (sub_eq_zero.mp hz').symm


/-- Actual smooth residue annihilator gap on the orthogonal complement of
its Gaussian ground line. The gauge/reference inner product is the
genuine real-line L² integral, not an abstract supplied projection. -/
theorem smooth_annihilator_complement_floor (a:ℝ) (ha:0 < a) (f f':ℝ→ℂ)
    (hf:∀ x, HasDerivAt f (f' x) x) (hfc':Continuous f')
    (hU:MemLp f 2 volume)
    (hH:MemLp (fun x=>f' x+(a*x) • f x) 2 volume)
    (ho : ∫ x, Real.exp (-a*x^2/2) • f x = 0) :
    2*a*(∫ x, ‖f x‖^2) ≤ ∫ x, ‖f' x+(a*x) • f x‖^2 := by
  let U := hU.toLp f
  let H := hH.toLp (fun x=>f' x+(a*x) • f x)
  have horth (w : Lp ℂ 2 (volume:Measure ℝ))
      (hw : ∃ c:ℂ, ∀ᵐ x ∂volume, w x = Real.exp (-a*x^2/2) • c) :
      ⟪w,U⟫_ℂ=0 := by
    obtain ⟨c,hc⟩ := hw
    rw [L2.inner_def]
    have he : (∫ x, ⟪w x,U x⟫_ℂ) =
        ∫ x, star c*(Real.exp (-a*x^2/2) • f x) := by
      apply integral_congr_ae
      filter_upwards [hc,hU.coeFn_toLp] with x hx hy
      rw [hx,hy,RCLike.inner_apply']
      simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.star_def]
      ring
    rw [he,integral_const_mul,ho,mul_zero]
  have hg := maximal_annihilator_gap a ha U H
    (smooth_weak_pairing a f f' hf hfc' hU hH) horth
  have hg' : (Real.sqrt (2*a)*‖U‖)^2≤‖H‖^2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hg 2
  rw [mul_pow,Real.sq_sqrt (by positivity),toLp_norm_sq f hU,toLp_norm_sq _ hH] at hg'
  exact hg'



/-- Coercivity with exactly the graph moments furnished by the smooth
magnetic cover theorem. The three L² moments provide the maximal test
pairing's actual L² input and output. -/
theorem smooth_graph_annihilator_floor (a:ℝ) (ha:0 < a) (f f':ℝ→ℂ)
    (hf:∀ x, HasDerivAt f (f' x) x) (hfc':Continuous f')
    (hF:Integrable (fun x => ‖f x‖^2))
    (hF':Integrable (fun x => ‖f' x‖^2))
    (hXF:Integrable (fun x => x^2*‖f x‖^2))
    (ho : ∫ x, Real.exp (-a*x^2/2) • f x = 0) :
    2*a*(∫ x, ‖f x‖^2) ≤ ∫ x, ‖f' x+(a*x) • f x‖^2 := by
  have hfc:Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hU := (memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable).2 hF
  have hD := (memLp_two_iff_integrable_sq_norm hfc'.aestronglyMeasurable).2 hF'
  have hX : MemLp (fun x:ℝ=>x • f x) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (continuous_id.smul hfc).aestronglyMeasurable).2
    simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using hXF
  have hAX : MemLp (fun x:ℝ => (a*x) • f x) 2 volume := by
    have he : (fun x:ℝ => (a*x) • f x) = a • (fun x:ℝ => x • f x) := by
      funext x
      rw [Pi.smul_apply,smul_smul]
    rw [he]
    exact hX.const_smul a
  have hH : MemLp (fun x=>f' x+(a*x) • f x) 2 volume := hD.add hAX
  exact smooth_annihilator_complement_floor a ha f f' hf hfc' hU hH ho


end
end XuGap.MagneticSmoothWeakPairing947
#print axioms XuGap.MagneticSmoothWeakPairing947.smooth_weak_pairing

#print axioms XuGap.MagneticSmoothWeakPairing947.smooth_annihilator_complement_floor

#print axioms XuGap.MagneticSmoothWeakPairing947.smooth_graph_annihilator_floor
