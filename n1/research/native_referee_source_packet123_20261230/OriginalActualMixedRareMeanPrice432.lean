import OriginalActualMixedMeanRare432
import OriginalActualMixedProductsWeighted432
import Mathlib.Tactic
/-! Actual full mixed rare residual mean budget (10.20).
Three complete split products, one actual E and one actual j in every
term, one fixed derivative-order constant; no absolute subtraction of
large affine terms and no extra Gaussian coordinates. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedRareMeanPrice432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedWindowExterior432
 OriginalActualMixedProducts432 OriginalActualMixedMeanRare432
 OriginalActualMixedProductsWeighted432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actual_mixed_rare_mean_price
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S0:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S0→∀ᶠs in 𝓝 0,curve a x s∈S0)
    (hpos:∀x∈S0,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S0→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j) ((F (a::p) x).L r j) 0)
    (hf:∀a p x,x∈S0→∀r,HasDerivAt (fun t=>(F p (curve a x t)).f r) ((F (a::p) x).f r) 0)
    (l:List M)(x:X)(hx:x∈S0)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T Shell A0 E0 Q0 J0:ℝ)
    (hρ:0≤ρ)(hT:1≤T)(hShell0:0≤Shell)(hA0:0≤A0)(hE0:0≤E0)(hQ0:0≤Q0)(hJ0:0≤J0)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤Shell)
    (hA:∀p,p.length≤l.length→∀i j,|mixedGram w (fun p=>F p x) p i j|≤
      A0*τ i^p.length*Real.exp (-((l.length:ℝ)+2)*(((l.length:ℝ)+2)*(((l.length:ℝ)+1)*ρ))*d i j))
    (hE:∀p,p.length≤l.length→∀i j,|mixedExteriorDefect w (fun p=>F p x) O 0 p j i|≤
      E0*τ i^p.length*Real.exp (-((l.length:ℝ)+2)*(((l.length:ℝ)+1)*ρ)*d i j))
    (hQ:∀p,p.length≤l.length→∀i j,|fullInverseMixed w (fun p=>F p x) p i j|≤
      Q0*τ i^p.length*Real.exp (-((l.length:ℝ)+1)*ρ*d i j))
    (hj:∀p,p.length≤l.length→∀i,|mixedSource w (fun p=>F p x) p i|≤J0*τ i^p.length)
    (i:G):
    |mixedMeanResidual w (fun p=>F p x) O l i|≤
      ((2:ℝ)^l.length*T^l.length*Shell)^3*A0*E0*Q0*J0*τ i^l.length:=by
  let k:=l.length
  let r2:=((k:ℝ)+1)*ρ
  let r1:=((k:ℝ)+2)*r2
  let C:=((2:ℝ)^k*T^k*Shell)
  let A:=mixedGram w (fun p=>F p x)
  let E:=fun p=>(mixedExteriorDefect w (fun p=>F p x) O 0 p)ᵀ
  let Q:=fullInverseMixed w (fun p=>F p x)
  let v:=mixedSource w (fun p=>F p x)
  have hT0:0≤T:=by linarith
  have hC:0≤C:=by dsimp [C];positivity
  have hr2:ρ≤r2:=by dsimp [r2];nlinarith [mul_nonneg (Nat.cast_nonneg k:0≤(k:ℝ)) hρ]
  have hr1:r2≤r1:=by
    dsimp [r1]
    have hr:0≤r2:=hρ.trans hr2
    nlinarith [mul_nonneg (Nat.cast_nonneg k:0≤(k:ℝ)) hr]
  have hmov (r:ℝ)(hr:ρ≤r)(x y:G):τ y≤τ x*T*Real.exp (r*d x y):=by
    apply (hmove x y).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (hd x y)))
      (mul_nonneg (hτ x) (by linarith))
  have hsh (r:ℝ)(hr:ρ≤r)(x:G):∑y:G,Real.exp (-r*d x y)≤Shell:=by
    have hterm (y:G):Real.exp (-r*d x y)≤Real.exp (-ρ*d x y):=by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hr (hd x y))
    exact (Finset.sum_le_sum fun y _=>hterm y).trans (hShell x)
  have hAE:∀p,p.length≤k→∀i j,|mixedMatProd A E p i j|≤
      (C*A0*E0)*τ i^p.length*Real.exp (-r1*d i j):=by
    intro p hp i j
    have h:=actual_mixed_matrix_product_budget A E d τ r1 T A0 E0 Shell k p hp
      (hρ.trans (hr2.trans hr1)) hT hA0 hE0 hShell0 hτ hd (hmov r1 (hr2.trans hr1))
      htri hA (fun p hp i j=>by
        change |mixedExteriorDefect w (fun q=>F q x) O 0 p j i|≤E0*τ i^p.length*Real.exp (-r1*d i j)
        rw [show -r1*d i j= -((l.length:ℝ)+2)*(((l.length:ℝ)+1)*ρ)*d i j by dsimp [r1,r2,k];ring]
        exact hE p hp i j) (hsh r1 (hr2.trans hr1)) i j
    apply h.trans_eq
    dsimp [C]
    ring
  have hAEQ:∀p,p.length≤k→∀i j,|mixedMatProd (mixedMatProd A E) Q p i j|≤
      (C*(C*A0*E0)*Q0)*τ i^p.length*Real.exp (-r2*d i j):=by
    intro p hp i j
    have h:=actual_mixed_matrix_product_budget (mixedMatProd A E) Q d τ r2 T (C*A0*E0) Q0 Shell k p hp
      (hρ.trans hr2) hT (by positivity) hQ0 hShell0 hτ hd (hmov r2 hr2) htri (fun p hp i j=>by
        rw [show -((k:ℝ)+2)*r2*d i j= -r1*d i j by dsimp [r1];ring]
        exact hAE p hp i j)
      (fun p hp i j=>by
        rw [show -r2*d i j= -((l.length:ℝ)+1)*ρ*d i j by dsimp [r2,k];ring]
        exact hQ p hp i j) (hsh r2 hr2) i j
    apply h.trans_eq
    dsimp [C]
    ring
  rw [actual_mixed_rare_residual_identity w F O S0 curve hzero hstay hpos hL hf l x hx]
  change |-mixedMatVec (mixedMatProd (mixedMatProd A E) Q) v l i|≤_
  rw [abs_neg]
  have h:=actual_mixed_vector_product_budget (mixedMatProd (mixedMatProd A E) Q) v
    d τ ρ T (C*(C*A0*E0)*Q0) J0 Shell k l (by rfl) hρ hT (by positivity) hJ0 hShell0 hτ hd hmove (fun p hp i j=>by
      rw [show -((k:ℝ)+1)*ρ*d i j= -r2*d i j by dsimp [r2];ring]
      exact hAEQ p hp i j) hj hShell i
  apply h.trans_eq
  dsimp [C,k]
  ring

end XuGap.OriginalActualMixedRareMeanPrice432
#print axioms XuGap.OriginalActualMixedRareMeanPrice432.actual_mixed_rare_mean_price
