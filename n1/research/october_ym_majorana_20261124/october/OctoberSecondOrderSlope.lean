-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGridParity
import OctoberEvenDifference
import OctoberFourthDerivatives

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience YM.Lattice YM.Bloch YM.Laurent YM.Exterior
open YM.Precision Finset
open scoped Topology NNReal BigOperators ContDiff

private theorem re_shop (n : Side) (F : Momentum → ℂ) :
    (shop n F).re = (cents n)⁻¹ * ∑ q : Site n,(F (mon q)).re := by
  unfold shop
  rw [← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]

/-- The original positive three-mode Hessian has quadratic mesh error.
    Its wave-exchange symmetry is required only at the two nonzero sites. -/
theorem finite_mesh_slope_quadratic {G : Gauge} {n : Side} {P : Link G n → ℝ} {F : Award G} {σ C : ℝ}
    (awards : Awards F P) (regular : AnalyticAt ℝ P 0) (firm : ∀ i j, Firm σ C (starTrack (F i j)))
    (b : G.ColorIndex) (side : 4 ≤ n.val) :
    |((transverseMode P b 2 - 2*transverseMode P b 1 + transverseMode P b 0) /
        ((2*Real.pi/n.val : ℝ):ℂ)^2).re - alphaPay b (profitable F)| ≤
      (5120/3:ℝ)*(C/σ^4)*(Real.pi/n.val)^2 := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let h := 2*Real.pi/(n.val:ℝ)
  let a (t : ℝ) := axes (t • (step (0:Axis) : Track))
  let f (q : Site n) (t : ℝ) := (A (a t) (mon q)).re
  let g (t : ℝ) := (cents n)⁻¹*∑ q, f q t
  let Q (q : Momentum) := (1/2:ℂ)*flareY 2 (fun t => A (a t) q)
  have hn : 0 < (n.val:ℝ) := side_pos n
  have hh : 0 < h := by dsimp [h]; positivity
  have gr (t : ℝ) : (shop n (A (a t))).re = g t := re_shop ..
  have fq (q : Site n) : ContDiff ℝ ω (fun t : ℝ => A (a t) (mon q)) := by
    let r : Track := fun i => (mon q i).re
    have he : axes r = mon q := axes_of_real (real_frequency q)
    rw [← he]
    exact (stroll_size (firm k k)).comp (contDiff_id.prodMk (contDiff_const (c:=exileE.symm r)))
  have sf (q) : ContDiff ℝ ω (f q) := Complex.reCLM.contDiff.comp (fq q)
  have sg : ContDiff ℝ ω g := contDiff_const.mul (ContDiff.sum fun q _ => sf q)
  have gd (j : ℕ) (t : ℝ) : iteratedDeriv j g t = (cents n)⁻¹*∑ q, iteratedDeriv j (f q) t := by
    dsimp only [g]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sum (fun q _ => (sf q).contDiffAt.of_le le_top)]
  have per (j : ℤ) : g (-((j:ℝ)*h)) = g ((j:ℝ)*h) := by
    have value := wilson_shop_integer_even awards regular k (firm k k) j
    have neg (t : ℝ) : -(a t) = a (-t) := by simp only [a,neg_smul,axes_flip]
    change shop n (A (-(a ((j:ℝ)*h)))) = shop n (A (a ((j:ℝ)*h))) at value
    rw [neg] at value
    exact (gr _).symm.trans ((congr_arg Complex.re value).trans (gr _))
  have mode (j : ℕ) (hj : 2*j ≤ n.val) : (transverseMode P b j).re = (1/2:ℝ)*g (j*h) := by
    rw [transverse_mode_grid awards b j hj]
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
    exact congr_arg _ (gr _)
  have target : (shop n Q).re = (1/2:ℝ)*iteratedDeriv 2 g 0 := by
    rw [re_shop,gd]
    have point (q : Site n) : (Q (mon q)).re = (1/2:ℝ)*iteratedDeriv 2 (f q) 0 := by
      let fc (t : ℝ) := A (a t) (mon q)
      change ((1/2:ℂ) * flareY 2 fc).re = _
      rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
      congr 1
      rw [iteratedDeriv_eq_iteratedFDeriv]
      change _ = iteratedFDeriv ℝ 2 (Complex.reCLM ∘ fc) 0 _
      rw [Complex.reCLM.iteratedFDeriv_comp_left (fq q).contDiffAt le_top]; rfl
    simp_rw [point]
    rw [← Finset.mul_sum]; ring
  have bound (t : ℝ) : |iteratedDeriv 4 g t| ≤ 1024*C/σ^4 := by
    have pts (q : Site n) : |iteratedDeriv 4 (f q) t| ≤ 1024*C/σ^4 := by
      let r : Track := fun i => (mon q i).re
      have he : axes r = mon q := axes_of_real (real_frequency q)
      simpa only [he] using external_strip_fourth_re (firm k k) t r
    rw [gd,abs_mul,abs_of_nonneg (inv_nonneg.mpr cents_pos.le)]
    calc
      _ ≤ (cents n)⁻¹*∑ _ : Site n, (1024*C/σ^4) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => pts q))
          (inv_nonneg.mpr cents_pos.le)
      _ = _ := by simp [cents]
  have diff := even_mesh_difference_bound hh sg (by simpa using per 1) (by simpa using per 2) bound
  let m := ((transverseMode P b 2 - 2*transverseMode P b 1 + transverseMode P b 0) / (h:ℂ)^2).re
  have ident : m-(shop n Q).re = (1/2:ℝ)*((g (2*h)-2*g h+g 0)/h^2 - iteratedDeriv 2 g 0) := by
    unfold m
    rw [← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.add_re,Complex.sub_re,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,mode 2 (by omega),mode 1 (by omega),
      mode 0 (by omega),target]
    simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul]; ring
  have step : |m-(shop n Q).re| ≤ (1/2:ℝ)*((7/12:ℝ)*(1024*C/σ^4)*h^2) := by
    rw [ident,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left diff (by norm_num)
  have quadrature := transverse_second_grid_to_alpha b firm n
  change |m-alphaPay b (profitable F)| ≤ _
  refine (abs_sub_le m ((shop n Q).re) _).trans ((add_le_add step quadrature).trans_eq ?_)
  dsimp only [h]; ring

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.finite_mesh_slope_quadratic
