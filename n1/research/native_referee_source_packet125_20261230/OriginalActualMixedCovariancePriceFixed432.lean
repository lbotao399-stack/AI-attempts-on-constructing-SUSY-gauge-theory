import OriginalActualMixedProductsPositive432
import OriginalActualMixedCovarianceSym432
import Mathlib.Tactic
/-! The literal mixed selected-window covariance correction keeps one
actual exterior defect in every term, with t at every positive order
and the genuine common endpoint root transfer. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedCovariancePriceFixed432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedWindowExterior432
 OriginalActualMixedMeanRare432 OriginalActualMixedProducts432 OriginalActualMixedCovarianceRare432
 OriginalActualMixedCovarianceSym432 OriginalActualMixedProductsPositive432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actual_mixed_covariance_rare_price_fixed
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S0:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S0→∀ᶠs in 𝓝 0,curve a x s∈S0)
    (hpos:∀x∈S0,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S0→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j) ((F (a::p) x).L r j) 0)
    (k:ℕ)(l:List M)(hl:l.length≤k)(x:X)(hx:x∈S0)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T Shell Q0 E0 t:ℝ)
    (hρ:0≤ρ)(hT:1≤T)(hShell0:0≤Shell)(hQ0:0≤Q0)(hE0:0≤E0)(ht:0≤t)(ht1:t≤1)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)(hsym:∀x y,d x y=d y x)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤Shell)
    (hQ:∀p,p.length≤k→∀i j,|fullInverseMixed w (fun p=>F p x) p i j|≤
      physicalCap Q0 t p*τ i^p.length*Real.exp (-((k:ℝ)+2)*(((k:ℝ)+1)*ρ)*d i j))
    (hE:∀p,p.length≤k→∀i j,|mixedExteriorDefect w (fun p=>F p x) O 0 p i j|≤
      physicalCap E0 t p*τ i^p.length*Real.exp (-((k:ℝ)+1)*ρ*d i j))
    (i j:G):
    |(mixedCov w (fun p=>F p x) O l-fullInverseMixed w (fun p=>F p x) l) i j|≤
      (2:ℝ)^k*physicalCap (Q0*E0) t l*T^(2*k)*Shell*τ i^l.length*Real.exp (-ρ*d i j):=by
  let r:=((k:ℝ)+1)*ρ
  let Q:=fullInverseMixed w (fun p=>F p x)
  let E:=mixedExteriorDefect w (fun p=>F p x) O 0
  let H:=mixedMatProd Q E l
  let D:=(2:ℝ)^k*physicalCap (Q0*E0) t l*T^k*Shell
  have hc:=physicalCap_nonneg (Q0*E0) t (mul_nonneg hQ0 hE0) ht l
  have hT0:0≤T:=by linarith
  have hD:0≤D:=by dsimp [D];positivity
  have hr:ρ≤r:=by dsimp [r];nlinarith [mul_nonneg (Nat.cast_nonneg k:0≤(k:ℝ)) hρ]
  have hmove' (a b:G):τ b≤τ a*T*Real.exp (r*d a b):=
    (hmove a b).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hr (hd a b))) (mul_nonneg (hτ a) (by linarith)))
  have hsh (a:G):∑b:G,Real.exp (-r*d a b)≤Shell:=by
    have hterm (b:G):Real.exp (-r*d a b)≤Real.exp (-ρ*d a b):=by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hr (hd a b))
    exact (Finset.sum_le_sum fun b _=>hterm b).trans (hShell a)
  have hH (a b:G):|H a b|≤D*τ a^l.length*Real.exp (-r*d a b):=
    actual_mixed_positive_matrix_product_budget Q E d τ r T Q0 E0 Shell t k l hl
      (hρ.trans hr) hT hQ0 hE0 hShell0 ht ht1 hτ hd hmove' htri hQ (fun p hp i j=>by
        rw [show -r*d i j= -((k:ℝ)+1)*ρ*d i j by dsimp [r];ring]
        exact hE p hp i j) hsh a b
  have hTpow:1≤T^k:=one_le_pow₀ hT
  let B:=D*T^k*τ i^l.length*Real.exp (-ρ*d i j)
  have hBbase:0≤D*T^k*τ i^l.length:=mul_nonneg (mul_nonneg hD (pow_nonneg hT0 _)) (pow_nonneg (hτ i) _)
  have hB:0≤B:=mul_nonneg hBbase (Real.exp_nonneg _)
  have hi:|H i j|≤B:=by
    apply (hH i j).trans
    dsimp [B]
    calc
      _≤D*T^k*τ i^l.length*Real.exp (-r*d i j):=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hD hTpow) (pow_nonneg (hτ i) _)) (Real.exp_nonneg _)
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ hBbase
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hr (hd i j)])
  have hj:|H j i|≤B:=by
    apply (hH j i).trans
    rw [hsym j i]
    have hp:τ j^l.length≤τ i^l.length*T^l.length*Real.exp ((l.length:ℝ)*ρ*d i j):=by
      have he:Real.exp (ρ*d i j)^l.length=Real.exp ((l.length:ℝ)*ρ*d i j):=by
        rw [←Real.exp_nat_mul,mul_assoc]
      calc
        _≤(τ i*T*Real.exp (ρ*d i j))^l.length:=pow_le_pow_left₀ (hτ j) (hmove i j) _
        _=_:=by rw [mul_pow,mul_pow,he]
    calc
      _≤D*(τ i^l.length*T^l.length*Real.exp ((l.length:ℝ)*ρ*d i j))*Real.exp (-r*d i j):=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hD) (Real.exp_nonneg _)
      _≤D*T^k*τ i^l.length*(Real.exp ((l.length:ℝ)*ρ*d i j)*Real.exp (-r*d i j)):=by
        have ht:=pow_le_pow_right₀ hT hl
        rw [show D*(τ i^l.length*T^l.length*Real.exp ((l.length:ℝ)*ρ*d i j))*Real.exp (-r*d i j)=
          D*T^l.length*τ i^l.length*(Real.exp ((l.length:ℝ)*ρ*d i j)*Real.exp (-r*d i j)) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht hD) (pow_nonneg (hτ i) _)) (by positivity)
      _≤B:=by
        have hk:(l.length:ℝ)≤k:=by exact_mod_cast hl
        dsimp [B]
        apply mul_le_mul_of_nonneg_left _ hBbase
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [r]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hρ) (hd i j)]
  rw [actual_mixed_covariance_rare_identity w F O S0 curve hzero hstay hpos hL l x hx]
  change |(1/2:ℝ)*(H i j+H j i)|≤_
  rw [abs_mul,show |(1/2:ℝ)|=(1/2:ℝ) by norm_num]
  calc
    _≤(1/2:ℝ)*(|H i j|+|H j i|):=mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _≤(1/2:ℝ)*(B+B):=mul_le_mul_of_nonneg_left (add_le_add hi hj) (by norm_num)
    _=_:=by dsimp [B,D];rw [two_mul k,pow_add];ring

end XuGap.OriginalActualMixedCovariancePriceFixed432
#print axioms XuGap.OriginalActualMixedCovariancePriceFixed432.actual_mixed_covariance_rare_price_fixed
