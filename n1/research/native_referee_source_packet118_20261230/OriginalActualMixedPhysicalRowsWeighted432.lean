import OriginalActualMixedPhysicalRows432
import OriginalActualPhysicalWeightedSourceJet432
import Mathlib.Tactic
/-! Actual weighted full mixed (10.17) rows. One common moment at total
derivative order, including the empty occurrence list. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedPhysicalRowsWeighted432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualMixedPhysicalRows432
variable {M:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def mixedNormalizedPath (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (u:List M) (r:R) (x:G):ℝ:=
  nativeRowPath w (F u) a d ρ r x / τ (a r)^u.length

omit [Fintype G] [Fintype R] in
theorem mixedNormalizedPath_nonneg (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (hτ:∀x,0<τ x)
    (u:List M) (r:R) (x:G):
    0≤mixedNormalizedPath w F a d ρ τ u r x:=
  div_nonneg (nativeRowPathNonneg _ _ _ _ _ _ _) (pow_nonneg (hτ _).le _)

omit [Fintype G] [Fintype R] in
theorem mixedNormalizedPath_restore (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (hτ:∀x,0<τ x)
    (u:List M) (r:R) (x:G):
    nativeRowPath w (F u) a d ρ r x=τ (a r)^u.length*mixedNormalizedPath w F a d ρ τ u r x:=by
  unfold mixedNormalizedPath
  field_simp [(hτ (a r)).ne']

omit [Fintype G] [DecidableEq G] [Fintype R] in
theorem mixedAnchor (a:R→G) (d:G→G→ℝ) (o:G) (P k:ℕ)
    (hd:∀x y,0≤d x y) (htri:∀r x,d o (a r)≤d o x+d (a r) x) (r:R) (x:G):
    ((1+d o (a r))^P)^k≤((1+d o x)^P)^k*(1+d (a r) x)^(P*k):=by
  simp only [←pow_mul]
  exact OriginalActualPhysicalWeightedSourceJet432.actual_root_polynomial_transfer a d o (P*k) hd htri r x

omit [Fintype G] [Fintype R] in
theorem literal_pair_price (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (l u v:List M)
    (μ:R→G→ℝ) (hρ:0≤ρ) (hτ:∀x,0<τ x)
    (hp:(u++v).Perm l)
    (htri:∀x y r,d x y≤d (a r) x+d (a r) y)
    (htransfer:∀r x,τ (a r)^l.length≤τ x^l.length*μ r x)
    (r:R) (x y:G):
    |w.coeff (F u) r x*w.coeff (F v) r y| * Real.exp (ρ*d x y)≤
      τ x^l.length*(μ r x*mixedNormalizedPath w F a d ρ τ u r x*
        mixedNormalizedPath w F a d ρ τ v r y):=by
  let N:=mixedNormalizedPath w F a d ρ τ
  have hN:∀p r x,0≤N p r x:=fun p r x=>mixedNormalizedPath_nonneg w F a d ρ τ hτ p r x
  have he:Real.exp (ρ*d x y)≤Real.exp (ρ*d (a r) x)*Real.exp (ρ*d (a r) y):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (htri x y r) hρ]
  have hlen:u.length+v.length=l.length:=by simpa using hp.length_eq
  calc
    _≤nativeRowPath w (F u) a d ρ r x * nativeRowPath w (F v) a d ρ r y:=by
      unfold nativeRowPath
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    _=τ (a r)^l.length*(N u r x*N v r y):=by
      rw [mixedNormalizedPath_restore w F a d ρ τ hτ u r x,
          mixedNormalizedPath_restore w F a d ρ τ hτ v r y]
      rw [←hlen,pow_add]
      ring
    _≤_ :=by
      have h:=mul_le_mul_of_nonneg_right (htransfer r x) (mul_nonneg (hN u r x) (hN v r y))
      exact h.trans_eq (by ring)

end XuGap.OriginalActualMixedPhysicalRowsWeighted432
#print axioms XuGap.OriginalActualMixedPhysicalRowsWeighted432.mixedNormalizedPath_nonneg
#print axioms XuGap.OriginalActualMixedPhysicalRowsWeighted432.mixedNormalizedPath_restore
#print axioms XuGap.OriginalActualMixedPhysicalRowsWeighted432.mixedAnchor
#print axioms XuGap.OriginalActualMixedPhysicalRowsWeighted432.literal_pair_price
