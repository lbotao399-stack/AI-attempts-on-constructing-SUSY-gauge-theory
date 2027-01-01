import OriginalActualPhysicalGramJet432
import OriginalActualFullGramWeighted851
import Mathlib.Tactic
/-! Actual (10.17) weighted Gram derivative from the literal native
retained affine row derivatives. Direction weight lives at the actual
row anchor and is transferred to the selected physical root. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWeightedGramJet432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualPhysicalGramJet432
variable {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def normalizedDerivativePath (w:Windows I G) (D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (r:R) (x:G):ℝ:=
  nativeRowPath w D a d ρ r x / τ (a r)

omit [Fintype G] [Fintype R] in
theorem normalizedDerivativePath_nonneg (w:Windows I G) (D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (ht:∀ x,0<τ x) (r:R) (x:G):
    0≤normalizedDerivativePath w D a d ρ τ r x:=
  div_nonneg (nativeRowPathNonneg _ _ _ _ _ _ _) (ht _).le

omit [Fintype G] [Fintype R] in
theorem derivative_path_restore (w:Windows I G) (D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (ht:∀ x,0<τ x) (r:R) (x:G):
    nativeRowPath w D a d ρ r x=
      τ (a r)*normalizedDerivativePath w D a d ρ τ r x:=by
  unfold normalizedDerivativePath
  field_simp [(ht _).ne']

omit [Fintype G] in
theorem actual_gram_jet_weighted_entry (w:Windows I G) (A D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (hρ:0≤ρ)
    (htri:∀ x y r,d x y≤d (a r) x+d (a r) y) (x y:G):
    weightAbs d ρ (fullGramJet w A D) x y≤
      ∑ r:R,(nativeRowPath w D a d ρ r x*nativeRowPath w A a d ρ r y+
        nativeRowPath w A a d ρ r x*nativeRowPath w D a d ρ r y):=by
  unfold weightAbs fullGramJet
  calc
    _≤(∑ r:R,|w.coeff D r x*w.coeff A r y+w.coeff A r x*w.coeff D r y|)*Real.exp (ρ*d x y):=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
    _≤_:=by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      have hprice:Real.exp (ρ*d x y)≤Real.exp (ρ*d (a r) x)*Real.exp (ρ*d (a r) y):=by
        rw [←Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (htri x y r) hρ])
      have h:=mul_le_mul_of_nonneg_right (abs_add_le (w.coeff D r x*w.coeff A r y)
        (w.coeff A r x*w.coeff D r y)) (Real.exp_nonneg (ρ*d x y))
      apply h.trans
      rw [abs_mul,abs_mul,add_mul]
      unfold nativeRowPath
      have h1:=mul_le_mul_of_nonneg_left hprice (mul_nonneg (abs_nonneg (w.coeff D r x)) (abs_nonneg (w.coeff A r y)))
      have h2:=mul_le_mul_of_nonneg_left hprice (mul_nonneg (abs_nonneg (w.coeff A r x)) (abs_nonneg (w.coeff D r y)))
      nlinarith only [h1,h2]

theorem actual_gram_jet_weighted_root_rows (w:Windows I G) (A D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (μ:R→G→ℝ)
    (Br Bc Dr Dc:ℝ) (hρ:0≤ρ) (hτ:∀ x,0<τ x)
    (hBr:0≤Br) (hDr:0≤Dr)
    (htri:∀ x y r,d x y≤d (a r) x+d (a r) y)
    (htransfer:∀ r x,τ (a r)≤τ x*μ r x)
    (hbaseRow:∀ r,∑ y:G,nativeRowPath w A a d ρ r y≤Br)
    (hderRow:∀ r,∑ y:G,normalizedDerivativePath w D a d ρ τ r y≤Dr)
    (hbaseCol:∀ x,∑ r:R,nativeRowPath w A a d ρ r x*μ r x≤Bc)
    (hderCol:∀ x,∑ r:R,normalizedDerivativePath w D a d ρ τ r x*μ r x≤Dc) (x:G):
    ∑ y:G,weightAbs d ρ (fullGramJet w A D) x y≤τ x*(Br*Dc+Dr*Bc):=by
  let L:=nativeRowPath w A a d ρ
  let V:=nativeRowPath w D a d ρ
  let N:=normalizedDerivativePath w D a d ρ τ
  have hL:∀ r x,0≤L r x:=fun r x=>nativeRowPathNonneg _ _ _ _ _ _ _
  have hV:∀ r x,0≤V r x:=fun r x=>nativeRowPathNonneg _ _ _ _ _ _ _
  have hN:∀ r x,0≤N r x:=fun r x=>normalizedDerivativePath_nonneg w D a d ρ τ hτ r x
  have hrestore:∀ r x,V r x=τ (a r)*N r x:=fun r x=>derivative_path_restore w D a d ρ τ hτ r x
  have hDrow (r:R):∑ y:G,V r y≤τ (a r)*Dr:=by
    simp_rw [hrestore,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hderRow r) (hτ _).le
  have hDcol:∑ r:R,V r x≤τ x*Dc:=by
    calc
      _=∑ r:R,τ (a r)*N r x:=Finset.sum_congr rfl fun r _=>hrestore r x
      _≤∑ r:R,τ x*(N r x*μ r x):=by
        apply Finset.sum_le_sum
        intro r _
        exact (mul_le_mul_of_nonneg_right (htransfer r x) (hN r x)).trans_eq (by ring)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hderCol x) (hτ x).le
  have hLcol:∑ r:R,L r x*τ (a r)≤τ x*Bc:=by
    calc
      _≤∑ r:R,τ x*(L r x*μ r x):=by
        apply Finset.sum_le_sum
        intro r _
        exact (mul_le_mul_of_nonneg_left (htransfer r x) (hL r x)).trans_eq (by ring)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hbaseCol x) (hτ x).le
  calc
    _≤∑ y:G,∑ r:R,(V r x*L r y+L r x*V r y):=Finset.sum_le_sum fun y _=>
      actual_gram_jet_weighted_entry w A D a d ρ hρ htri x y
    _=∑ r:R,(V r x*(∑ y:G,L r y)+L r x*(∑ y:G,V r y)):=by
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _≤∑ r:R,(V r x*Br+L r x*(τ (a r)*Dr)):=by
      exact Finset.sum_le_sum fun r _=>add_le_add
        (mul_le_mul_of_nonneg_left (hbaseRow r) (hV r x))
        (mul_le_mul_of_nonneg_left (hDrow r) (hL r x))
    _=(∑ r:R,V r x)*Br+(∑ r:R,L r x*τ (a r))*Dr:=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
    _≤_:=by
      have h1:=mul_le_mul_of_nonneg_right hDcol hBr
      have h2:=mul_le_mul_of_nonneg_right hLcol hDr
      nlinarith only [h1,h2]

end XuGap.OriginalActualPhysicalWeightedGramJet432
#print axioms XuGap.OriginalActualPhysicalWeightedGramJet432.normalizedDerivativePath_nonneg
#print axioms XuGap.OriginalActualPhysicalWeightedGramJet432.derivative_path_restore
#print axioms XuGap.OriginalActualPhysicalWeightedGramJet432.actual_gram_jet_weighted_entry
#print axioms XuGap.OriginalActualPhysicalWeightedGramJet432.actual_gram_jet_weighted_root_rows
