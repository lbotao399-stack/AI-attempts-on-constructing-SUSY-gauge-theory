import ActualOldNativeSelectedGramBindingUnified432
import OriginalActualHeldScorePrice432
import Mathlib.Tactic
/-! Derivatives of the same actual weighted affine rows, not an
independent matrix or source. Active projection and all row/flag
decisions fixed on selected protected chart. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalGramJet432
open Sprint19 ActualSelectedGramWindowBinding851
variable {I G R:Type} [DecidableEq G] [Fintype R]

def fullGramJet (w:Windows I G) (A D:Rows G R):Matrix G G ℝ:=
  fun x y=>∑ r:R,(w.coeff D r x*w.coeff A r y+w.coeff A r x*w.coeff D r y)

def fullSourceJet (w:Windows I G) (A D:Rows G R):G→ℝ:=
  fun x=>∑ r:R,(w.coeff D r x*A.f r+w.coeff A r x*D.f r)

omit [Fintype R] in
theorem actual_coeff_curve (w:Windows I G) (rows:ℝ→Rows G R) (D:Rows G R) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s) (r:R) (x:G):
    HasDerivAt (fun t=>w.coeff (rows t) r x) (w.coeff D r x) s:=by
  by_cases hx:x∈w.active
  · simpa [Windows.coeff,hx] using hL r x
  · simp only [Windows.coeff,if_neg hx]
    exact hasDerivAt_const s 0

theorem actual_fullGram_curve (w:Windows I G) (rows:ℝ→Rows G R) (D:Rows G R) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s) (x y:G):
    HasDerivAt (fun t=>fullSelectedGram w (rows t) x y)
      (fullGramJet w (rows s) D x y) s:=by
  unfold fullSelectedGram fullGramJet
  apply HasDerivAt.add_const
  exact HasDerivAt.fun_sum fun r _=>
    (actual_coeff_curve w rows D s hL r x).mul (actual_coeff_curve w rows D s hL r y)

theorem actual_fullSource_curve (w:Windows I G) (rows:ℝ→Rows G R) (D:Rows G R) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s)
    (hf:∀ r,HasDerivAt (fun t=>(rows t).f r) (D.f r) s) (x:G):
    HasDerivAt (fun t=>fullSelectedSource w (rows t) x)
      (fullSourceJet w (rows s) D x) s:=by
  unfold fullSelectedSource fullSourceJet
  exact HasDerivAt.fun_sum fun r _=>
    (actual_coeff_curve w rows D s hL r x).mul (hf r)

theorem actual_fullGram_jet_entry_price (w:Windows I G) (A D:Rows G R) (x y:G)
    (L₀ L₁:ℝ) (h0:0≤L₀) (h1:0≤L₁)
    (hAcx:∑ r:R,|w.coeff A r x|≤L₀)
    (hAcy:∑ r:R,|w.coeff A r y|≤L₀)
    (hDcx:∑ r:R,|w.coeff D r x|≤L₁)
    (hDcy:∑ r:R,|w.coeff D r y|≤L₁):
    |fullGramJet w A D x y|≤2*L₀*L₁:=by
  have hA (r:R):|w.coeff A r y|≤L₀:=
    (Finset.single_le_sum (fun _ _=>abs_nonneg _) (Finset.mem_univ r)).trans hAcy
  have hD (r:R):|w.coeff D r y|≤L₁:=
    (Finset.single_le_sum (fun _ _=>abs_nonneg _) (Finset.mem_univ r)).trans hDcy
  unfold fullGramJet
  calc
    _≤∑ r:R,|w.coeff D r x*w.coeff A r y+w.coeff A r x*w.coeff D r y|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ r:R,(|w.coeff D r x| *L₀+|w.coeff A r x| *L₁):=by
      apply Finset.sum_le_sum
      intro r _
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hA r) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hD r) (abs_nonneg _))
    _=(∑ r:R,|w.coeff D r x|)*L₀+(∑ r:R,|w.coeff A r x|)*L₁:=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul]
    _≤_:=by
      have ha:=mul_le_mul_of_nonneg_right hAcx h1
      have hb:=mul_le_mul_of_nonneg_right hDcx h0
      nlinarith only [ha,hb]

theorem actual_fullSource_jet_incident_price (w:Windows I G) (A D:Rows G R) (x:G)
    (L₀ L₁ F₀ F₁:ℝ) (_h0:0≤L₀) (_h1:0≤L₁) (hf0:0≤F₀) (hf1:0≤F₁)
    (hAc:∑ r:R,|w.coeff A r x|≤L₀)
    (hDc:∑ r:R,|w.coeff D r x|≤L₁)
    (hF:∀ r,w.coeff D r x≠0→|A.f r|≤F₀)
    (hDF:∀ r,w.coeff A r x≠0→|D.f r|≤F₁):
    |fullSourceJet w A D x|≤L₁*F₀+L₀*F₁:=by
  have hf (r:R):|w.coeff D r x*A.f r|≤|w.coeff D r x| *F₀:=by
    by_cases h:w.coeff D r x=0
    · simp [h]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hF r h) (abs_nonneg _)
  have hd (r:R):|w.coeff A r x*D.f r|≤|w.coeff A r x| *F₁:=by
    by_cases h:w.coeff A r x=0
    · simp [h]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hDF r h) (abs_nonneg _)
  unfold fullSourceJet
  calc
    _≤∑ r:R,|w.coeff D r x*A.f r+w.coeff A r x*D.f r|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ r:R,(|w.coeff D r x| *F₀+|w.coeff A r x| *F₁):=by
      exact Finset.sum_le_sum fun r _=>(abs_add_le _ _).trans (add_le_add (hf r) (hd r))
    _=(∑ r:R,|w.coeff D r x|)*F₀+(∑ r:R,|w.coeff A r x|)*F₁:=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_right hDc hf0) (mul_le_mul_of_nonneg_right hAc hf1)

end XuGap.OriginalActualPhysicalGramJet432
#print axioms XuGap.OriginalActualPhysicalGramJet432.actual_coeff_curve
#print axioms XuGap.OriginalActualPhysicalGramJet432.actual_fullGram_curve
#print axioms XuGap.OriginalActualPhysicalGramJet432.actual_fullSource_curve
#print axioms XuGap.OriginalActualPhysicalGramJet432.actual_fullGram_jet_entry_price
#print axioms XuGap.OriginalActualPhysicalGramJet432.actual_fullSource_jet_incident_price
