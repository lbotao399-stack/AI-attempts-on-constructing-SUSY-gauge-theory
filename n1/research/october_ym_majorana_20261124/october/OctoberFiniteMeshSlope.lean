-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGrid
import OctoberStripDerivatives

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience YM.Lattice YM.Bloch YM.Laurent YM.Exterior
open YM.Precision Finset
open scoped Topology NNReal BigOperators ContDiff

private theorem external_site {A : Momentum → Momentum → ℂ} {σ C h : ℝ}
    (firm : Firm σ C (starTrack A)) (hh : 0<h) (q : Track) :
    let f := fun t : ℝ => A (axes (t • (step (0:Axis) : Track))) (axes q)
    |((f (2*h)).re - 2*(f h).re + (f 0).re)/h^2 - (flareY 2 f).re| ≤ (64*C/σ^3)*h := by
  intro f
  let g := Complex.reCLM ∘ f
  have pack : ContDiff ℝ ω (fun z : ℝ × Gaia => A (axes (z.1 • (step (0:Axis):Track))) (axes (exileE z.2))) :=
    stroll_size firm
  have sf : ContDiff ℝ ω f := pack.comp (contDiff_id.prodMk (contDiff_const (c:=exileE.symm q)))
  have sg : ContDiff ℝ ω g := Complex.reCLM.contDiff.comp sf
  have derivs (j : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g t) t := by
    rw [iteratedDeriv_succ]
    exact (sg.differentiable_iteratedDeriv j (WithTop.coe_lt_top _) t).hasDerivAt
  have first (t : ℝ) : HasDerivAt g (iteratedDeriv 1 g t) t := by simpa using derivs 0 t
  have second : iteratedDeriv 2 g 0 = (flareY 2 f).re := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ 2 (Complex.reCLM ∘ f) 0 _ = _
    rw [Complex.reCLM.iteratedFDeriv_comp_left sf.contDiffAt le_top]
    rfl
  have b := external_difference_bound hh first (derivs 1) (derivs 2)
    (fun x _ => external_strip_third_re firm x q)
  simpa only [second,g,Function.comp_apply,Complex.reCLM_apply] using b

private theorem re_shop (n : Side) (F : Momentum → ℂ) :
    (shop n F).re = (cents n)⁻¹ * ∑ q : Site n,(F (mon q)).re := by
  unfold shop
  rw [← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]

/-- Finite-side error of the three real Wilson Fourier modes for the very trace
    that represents the determinant and supplies its continuum coefficient. -/
theorem finite_mesh_slope {G : Gauge} {n : Side} {P : Link G n → ℝ} {F : Award G} {σ C : ℝ}
    (awards : Awards F P) (firm : ∀ i j, Firm σ C (starTrack (F i j))) (b : G.ColorIndex)
    (side : 4 ≤ n.val) :
    |((transverseMode P b 2 - 2*transverseMode P b 1 + transverseMode P b 0) /
        ((2*Real.pi / n.val : ℝ):ℂ)^2).re - alphaPay b (profitable F)| ≤
      96*Real.pi*C/(n.val*σ^3) := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let h := 2*Real.pi/(n.val:ℝ)
  let f (q : Site n) (t : ℝ) := A (axes (t • (step (0:Axis) : Track))) (mon q)
  let Q (q : Momentum) := (1/2:ℂ) * flareY 2 (fun t => A (axes (t • (step (0:Axis):Track))) q)
  have hn : 0 < (n.val:ℝ) := side_pos n
  have hh : 0 < h := by dsimp [h]; positivity
  have mode (j : ℕ) (hj : 2*j≤n.val) : (transverseMode P b j).re =
      (1/2:ℝ)*(cents n)⁻¹ * ∑ q : Site n,(f q (j*h)).re := by
    rw [transverse_mode_grid awards b j hj]
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,re_shop]
    simp only [mul_assoc]
    rfl
  have density : (shop n Q).re = (1/2:ℝ)*(cents n)⁻¹ * ∑ q : Site n, (flareY 2 (f q)).re := by
    rw [re_shop]
    unfold Q
    simp only [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,← mul_sum]
    ring
  let E (q : Site n) := ((f q (2*h)).re - 2*(f q h).re + (f q 0).re)/h^2 - (flareY 2 (f q)).re
  have point (q : Site n) : |E q| ≤ (64*C/σ^3)*h := by
    let r : Track := fun i => (mon q i).re
    have he : axes r = mon q := axes_of_real (real_frequency q)
    have eq := external_site (firm k k) hh r
    dsimp only at eq
    rw [he] at eq
    exact eq
  let result := ((transverseMode P b 2 - 2*transverseMode P b 1 + transverseMode P b 0) / (h:ℂ)^2).re
  have linear : result - (shop n Q).re = (1/2:ℝ)*(cents n)⁻¹ * ∑ q, E q := by
    unfold result E
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re,Complex.add_re,Complex.sub_re,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,mode 2 (by omega),
      mode 1 (by omega),mode 0 (by omega),density]
    simp only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,Nat.cast_one,one_mul,
      sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
    ring
  have error : |result - (shop n Q).re| ≤ (32*C/σ^3)*h := by
    rw [linear,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)*(cents n)⁻¹)]
    calc
      _ ≤ (1/2:ℝ)*(cents n)⁻¹ * ∑ _ : Site n, ((64*C/σ^3)*h) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => point q))
          (by positivity)
      _ = _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        change _ * ((cents n)*_) = _
        field_simp [(cents_pos (m:=n)).ne']
        ring
  have integral := transverse_strip_grid_to_alpha b firm n
  change |(shop n Q).re - alphaPay b (profitable F)| ≤ _ at integral
  change |result - alphaPay b (profitable F)| ≤ _
  refine (abs_sub_le _ ((shop n Q).re) _).trans ((add_le_add error integral).trans_eq ?_)
  dsimp [h]
  ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.finite_mesh_slope
