import XuGap.ActualNativeComplexPrincipalLocal
import XuGap.ActualNativePuncturedPeriodic
namespace XuGap.ActualNativeComplexAway
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexWilson
open XuGap.ActualNativeWilsonScaledDenominator
open XuGap.ActualNativeComplexFilled XuGap.ActualNativeComplexPrincipalLocal
open XuGap.ActualNativePuncturedPeriodic
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeActualSmoothBand947

theorem coneWidth_le_one_fourth:coneWidth≤1/4:=(min_le_left _ _).trans (min_le_left _ _)

theorem coneWidth_le_strip:coneWidth≤uniformWidth/(4*Real.pi):=(min_le_left _ _).trans (min_le_right _ _)

theorem cone_im_bound (r:ℝ) (hr:r≤Real.pi):
    coneWidth*r≤uniformWidth/4:=by
  have hc:=mul_le_mul_of_nonneg_left hr coneWidth_pos.le
  refine hc.trans ?_
  have h:=mul_le_mul_of_nonneg_right coneWidth_le_strip Real.pi_pos.le
  convert h using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem cone_point_norm (q:Fin 4→ℂ) (R:ℝ) (hR:0≤R)
    (hreal:∀ i,|(q i).re|≤R) (him:∀ i,|(q i).im|≤coneWidth*R)
    (i:Fin 4):‖q i‖≤2*R:=by
  have h:=norm_add_le ((q i).re:ℂ) (((q i).im:ℂ)*Complex.I)
  rw [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  linarith [hreal i,him i,mul_le_mul_of_nonneg_right coneWidth_le_one_fourth hR]

/-- General exact cone spin upper retaining the actual principal radius,
rather than the nonprincipal alias lower π/M. -/
theorem cone_spin_bound (q:Fin 4→ℂ) (theta:ℝ) (ht:0≤theta)
    (hreal:∀ i,|(q i).re|≤Real.pi)
    (hR:0<‖fun i:Fin 4=>(q i).re‖)
    (him:∀ i,|(q i).im|≤coneWidth*‖fun j:Fin 4=>(q j).re‖)
    (i:Fin 4):
    ‖(theta:ℂ)*Complex.sin (q i)/denom q‖≤
      2*Real.exp 1*Real.pi^2*theta/‖fun j:Fin 4=>(q j).re‖:=by
  let R:=‖fun i:Fin 4=>(q i).re‖
  have hR0:0<R:=hR
  have hRp:R≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>by simpa [Real.norm_eq_abs] using hreal i)
  have hp:∀ i,|(q i).re|≤R:=fun i=>by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg (fun j:Fin 4=>(q j).re))).mp le_rfl i
  have hi1:|(q i).im|≤1:=by
    have h:=(him i).trans (cone_im_bound R hRp)
    linarith [uniformWidth_le_half]
  have hs:=sin_order_one (q i) hi1
  have hnorm:=cone_point_norm q R hR0.le hp him i
  have hs2:‖Complex.sin (q i)‖≤2*Real.exp 1*R:=
    hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hnorm (Real.exp_pos 1).le])
  have hd:=denom_real_cone q hreal hR him
  have hd0:0<(R/Real.pi)^2:=by positivity
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  calc
    _≤theta*(2*Real.exp 1*R)/((R/Real.pi)^2):=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 ht) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hd0 hd)
    _=_:=by field_simp [hR0.ne',Real.pi_ne_zero];ring

theorem q0_re_norm (k:ℕ) (p:Fin 4→ℂ):
    ‖fun i:Fin 4=>(q0 k p i).re‖=‖fun i:Fin 4=>(p i).re‖/((2*k+1:ℕ):ℝ):=by
  have he:(fun i:Fin 4=>(q0 k p i).re)=
      (((2*k+1:ℕ):ℝ)⁻¹) • (fun i:Fin 4=>(p i).re):=by
    funext i
    rw [q0_eq,Complex.div_natCast_re]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  ring

theorem q0_cone (k:ℕ) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤coneWidth*‖fun j:Fin 4=>(p j).re‖):
    (∀ i,|(q0 k p i).re|≤Real.pi)∧
      (∀ i,|(q0 k p i).im|≤coneWidth*‖fun j:Fin 4=>(q0 k p j).re‖):=by
  have hm:0<((2*k+1:ℕ):ℝ):=by positivity
  have hm1:1≤((2*k+1:ℕ):ℝ):=by exact_mod_cast (show 1≤2*k+1 by omega)
  constructor
  · intro i
    rw [q0_eq,Complex.div_natCast_re,abs_div,abs_of_pos hm]
    exact (div_le_self (abs_nonneg _) hm1).trans (hp i)
  · intro i
    rw [q0_eq,Complex.div_natCast_im,abs_div,abs_of_pos hm,q0_re_norm]
    exact (div_le_div_of_nonneg_right (him i) hm.le).trans_eq (by ring)

theorem principal_raw_bound (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (hr:0<r)
    (hR:r≤‖fun j:Fin 4=>(p j).re‖)
    (hp:∀ i,|(p i).re|≤Real.pi)
    (him:∀ i,|(p i).im|≤coneWidth*r) (i:Fin 4):
    ‖rawTerm k (q0 k p) i‖≤boxB^32*(2*Real.exp 1*Real.pi^2/r):=by
  have hR0:=hr.trans_le hR
  have hRp:‖fun j:Fin 4=>(p j).re‖≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>by simpa [Real.norm_eq_abs] using hp i)
  have hm:0<((2*k+1:ℕ):ℝ):=by positivity
  have hi(i:Fin 4):|(p i).im|≤1:=by
    have hh:=(him i).trans (cone_im_bound r (hR.trans hRp))
    linarith [uniformWidth_le_half]
  have hq:=q0_cone k p hp (fun j=>(him j).trans (mul_le_mul_of_nonneg_left hR coneWidth_pos.le))
  have hod:0<‖fun j:Fin 4=>(q0 k p j).re‖:=by rw [q0_re_norm]; positivity
  have hs:=cone_spin_bound (q0 k p) ((2*k+1:ℕ):ℝ)⁻¹ (by positivity) hq.1 hod hq.2 i
  rw [q0_re_norm] at hs
  have hs':‖(((2*k+1:ℕ):ℂ)⁻¹)*Complex.sin (q0 k p i)/denom (q0 k p)‖≤2*Real.exp 1*Real.pi^2/r:=by
    push_cast at hs ⊢
    apply hs.trans
    have he:2*Real.exp 1*Real.pi^2*((2*k+1:ℝ))⁻¹/(‖fun j:Fin 4=>(p j).re‖/(2*k+1:ℝ)) =
      2*Real.exp 1*Real.pi^2/‖fun j:Fin 4=>(p j).re‖:=by
      field_simp [hR0.ne',show (2*(k:ℝ)+1)≠0 by positivity]
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) hr hR
  have hb:=alias_complexBox_weight8 k p 0 hp hi (centeredAliases_arg k (fun i=>(p i).re) hp 0 (centeredAliases_zero k))
  have hb':‖complexBox k (q0 k p)‖^8≤boxB^32:=by
    simpa [q0,XuGap.NativeSmoothBandAliasSum947.aliasWeight,XuGap.NativeSmoothBandAliasSum947.axisWeight] using hb
  unfold rawTerm
  rw [norm_mul,norm_pow]
  exact mul_le_mul hb' hs' (norm_nonneg _) (pow_nonneg boxB_pos.le _)

#print axioms XuGap.ActualNativeComplexAway.coneWidth_le_one_fourth
#print axioms XuGap.ActualNativeComplexAway.coneWidth_le_strip
#print axioms XuGap.ActualNativeComplexAway.cone_im_bound
#print axioms XuGap.ActualNativeComplexAway.cone_point_norm
#print axioms XuGap.ActualNativeComplexAway.cone_spin_bound
#print axioms XuGap.ActualNativeComplexAway.q0_re_norm
#print axioms XuGap.ActualNativeComplexAway.q0_cone
#print axioms XuGap.ActualNativeComplexAway.principal_raw_bound
end
end XuGap.ActualNativeComplexAway
