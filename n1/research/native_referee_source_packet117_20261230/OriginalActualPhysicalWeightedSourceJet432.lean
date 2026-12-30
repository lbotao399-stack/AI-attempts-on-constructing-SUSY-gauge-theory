import OriginalActualPhysicalWeightedGramJet432
import Mathlib.Tactic
/-! True physical rooted source derivative and column symmetry for
(10.17), including the actual polynomial distance transfer. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWeightedSourceJet432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualPhysicalGramJet432 OriginalActualPhysicalWeightedGramJet432
variable {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

omit [Fintype G] [DecidableEq G] [Fintype R] in
theorem actual_root_polynomial_transfer (a:R→G) (d:G→G→ℝ) (o:G) (k:ℕ)
    (hd:∀ x y,0≤d x y) (ht:∀ r x,d o (a r)≤d o x+d (a r) x) (r:R) (x:G):
    (1+d o (a r))^k≤(1+d o x)^k*(1+d (a r) x)^k:=by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by linarith [hd o (a r)])
  nlinarith [ht r x,mul_nonneg (hd o x) (hd (a r) x)]

omit [Fintype G] in
theorem actual_gram_jet_symmetric (w:Windows I G) (A D:Rows G R) (x y:G):
    fullGramJet w A D x y=fullGramJet w A D y x:=by
  unfold fullGramJet
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem actual_gram_jet_weighted_root_columns (w:Windows I G) (A D:Rows G R)
    (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (B:ℝ)
    (hsym:∀ x y,d x y=d y x)
    (hr:∀ x,∑ y:G,weightAbs d ρ (fullGramJet w A D) x y≤τ x*B) (x:G):
    ∑ y:G,weightAbs d ρ (fullGramJet w A D) y x≤τ x*B:=by
  calc
    _=∑ y:G,weightAbs d ρ (fullGramJet w A D) x y:=by
      apply Finset.sum_congr rfl
      intro y _
      unfold weightAbs
      rw [actual_gram_jet_symmetric w A D y x,hsym y x]
    _≤_:=hr x

omit [Fintype G] in
theorem actual_affine_jet_weighted_root (w:Windows I G) (A D:Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (μ:R→G→ℝ)
    (Bc Dc F₀ F₁:ℝ) (hρ:0≤ρ) (hd:∀ x y,0≤d x y) (hτ:∀ x,0<τ x)
    (hF₀:0≤F₀) (hF₁:0≤F₁)
    (htransfer:∀ r x,τ (a r)≤τ x*μ r x)
    (hbaseCol:∀ x,∑ r:R,nativeRowPath w A a d ρ r x*μ r x≤Bc)
    (hderCol:∀ x,∑ r:R,normalizedDerivativePath w D a d ρ τ r x*μ r x≤Dc) (x:G)
    (hf:∀ r,w.coeff D r x≠0→|A.f r|≤F₀)
    (hdf:∀ r,w.coeff A r x≠0→|D.f r|≤τ (a r)*F₁):
    |fullSourceJet w A D x|≤τ x*(F₀*Dc+F₁*Bc):=by
  let L:=nativeRowPath w A a d ρ
  let V:=nativeRowPath w D a d ρ
  let N:=normalizedDerivativePath w D a d ρ τ
  have hL:∀ r x,0≤L r x:=fun r x=>nativeRowPathNonneg _ _ _ _ _ _ _
  have hN:∀ r x,0≤N r x:=fun r x=>normalizedDerivativePath_nonneg w D a d ρ τ hτ r x
  have hrestore:∀ r x,V r x=τ (a r)*N r x:=fun r x=>derivative_path_restore w D a d ρ τ hτ r x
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
  have hD (r:R):|w.coeff D r x*A.f r|≤V r x*F₀:=by
    by_cases h:w.coeff D r x=0
    · simp [h,V,nativeRowPath]
    · rw [abs_mul]
      have hprice:|w.coeff D r x|≤V r x:=
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd _ _)))
      exact mul_le_mul hprice (hf r h) (abs_nonneg _) (nativeRowPathNonneg _ _ _ _ _ _ _)
  have hA (r:R):|w.coeff A r x*D.f r|≤L r x*(τ (a r)*F₁):=by
    by_cases h:w.coeff A r x=0
    · simp [h,L,nativeRowPath]
    · rw [abs_mul]
      have hprice:|w.coeff A r x|≤L r x:=
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd _ _)))
      exact mul_le_mul hprice (hdf r h) (abs_nonneg _) (hL r x)
  unfold fullSourceJet
  calc
    _≤∑ r:R,|w.coeff D r x*A.f r+w.coeff A r x*D.f r|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ r:R,(V r x*F₀+L r x*(τ (a r)*F₁)):=Finset.sum_le_sum fun r _=>
      (abs_add_le _ _).trans (add_le_add (hD r) (hA r))
    _=(∑ r:R,V r x)*F₀+(∑ r:R,L r x*τ (a r))*F₁:=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
    _≤_:=by
      have h1:=mul_le_mul_of_nonneg_right hDcol hF₀
      have h2:=mul_le_mul_of_nonneg_right hLcol hF₁
      nlinarith only [h1,h2]

end XuGap.OriginalActualPhysicalWeightedSourceJet432
#print axioms XuGap.OriginalActualPhysicalWeightedSourceJet432.actual_root_polynomial_transfer
#print axioms XuGap.OriginalActualPhysicalWeightedSourceJet432.actual_gram_jet_symmetric
#print axioms XuGap.OriginalActualPhysicalWeightedSourceJet432.actual_gram_jet_weighted_root_columns
#print axioms XuGap.OriginalActualPhysicalWeightedSourceJet432.actual_affine_jet_weighted_root
