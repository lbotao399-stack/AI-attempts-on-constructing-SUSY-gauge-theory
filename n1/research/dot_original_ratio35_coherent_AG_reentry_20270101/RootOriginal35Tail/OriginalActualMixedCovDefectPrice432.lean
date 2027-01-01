import OriginalActualMixedCovDefect432
import OriginalActualMixedCovariancePriceFixed432
import Mathlib.Tactic
/-! Physical ratio E=AC-I numerical price at every mixed order,
from the actual C-Q window error and actual Gram. Each derivative
retains the rare exterior factor, and positive orders retain t. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedCovDefectPrice432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsFixedOrder432
 OriginalActualMixedMeanRare432 OriginalActualMixedWindowExterior432 OriginalActualMixedProducts432
 OriginalActualMixedProductsPositive432 OriginalActualMixedCovarianceRare432
 OriginalActualMixedCovarianceSym432 OriginalActualMixedCovariancePriceFixed432
 OriginalActualMixedCovDefect432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actual_mixed_cov_defect_rare_price
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j) ((F (a::p) x).L r j) 0)
    (k:ℕ)(l:List M)(hl:l.length≤k)(x:X)(hx:x∈S)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T Shell A0 Q0 E0 t:ℝ)
    (hρ:0≤ρ)(hT:1≤T)(hShell0:0≤Shell)(hA0:0≤A0)(hQ0:0≤Q0)(hE0:0≤E0)(ht:0≤t)(ht1:t≤1)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)(hsym:∀x y,d x y=d y x)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤Shell)
    (hA:∀p,p.length≤k→∀i j,|mixedGram w (fun p=>F p x) p i j|≤
      physicalCap A0 t p*τ i^p.length*Real.exp (-((k:ℝ)+2)*ρ*d i j))
    (hQ:∀p,p.length≤k→∀i j,|fullInverseMixed w (fun p=>F p x) p i j|≤
      physicalCap Q0 t p*τ i^p.length*Real.exp (-((k:ℝ)+2)*(((k:ℝ)+1)*ρ)*d i j))
    (hE:∀p,p.length≤k→∀i j,|mixedExteriorDefect w (fun p=>F p x) O 0 p i j|≤
      physicalCap E0 t p*τ i^p.length*Real.exp (-((k:ℝ)+1)*ρ*d i j))
    (i j:G):
    |mixedCovDefect w (fun p=>F p x) O l i j|≤
      (2:ℝ)^k*physicalCap (A0*((2:ℝ)^k*Q0*E0*T^(2*k)*Shell)) t l*T^k*Shell*
        τ i^l.length*Real.exp (-ρ*d i j):=by
  let D0:=(2:ℝ)^k*Q0*E0*T^(2*k)*Shell
  have hT0:0≤T:=by linarith
  have hD0:0≤D0:=by dsimp [D0];positivity
  have hD:∀p,p.length≤k→∀i j,|mixedCovMinusInv w (fun p=>F p x) O p i j|≤
    physicalCap D0 t p*τ i^p.length*Real.exp (-ρ*d i j):=by
    intro p hp i j
    have h:=actual_mixed_covariance_rare_price_fixed w F O S curve hzero hstay hpos hL k p hp x hx
      d τ ρ T Shell Q0 E0 t hρ hT hShell0 hQ0 hE0 ht ht1 hτ hd hsym hmove htri hShell hQ hE i j
    apply h.trans_eq
    by_cases hp0:p=[]
    · simp only [physicalCap,if_pos hp0,D0];ring
    · simp only [physicalCap,if_neg hp0,D0];ring
  rw [actual_mixed_cov_defect_rare_identity w F O S curve hzero hstay hpos hL l x hx]
  exact actual_mixed_positive_matrix_product_budget (mixedGram w (fun p=>F p x))
    (mixedCovMinusInv w (fun p=>F p x) O) d τ ρ T A0 D0 Shell t k l hl
    hρ hT hA0 hD0 hShell0 ht ht1 hτ hd hmove htri hA hD hShell i j

end XuGap.OriginalActualMixedCovDefectPrice432
#print axioms XuGap.OriginalActualMixedCovDefectPrice432.actual_mixed_cov_defect_rare_price
