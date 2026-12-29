import XuGap.ActualMagneticGraphBound
namespace XuGap.ActualNativeStationaryRows
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix
open XuGap.ActualMagneticGraphBound
variable {I α:Type*} [Fintype I]

/-- A literal stationary row term, with one curvature or two curvature
labels and recorded connected radius. The second factor is absent for
degree one; transported spin/color coefficients are in coef. -/
structure RowTerm where
  coef:ℂ
  radius:ℕ
  first:ℂ
  second:Option ℂ
  winding:Bool

def RowTerm.val (t:RowTerm):ℂ:=t.coef*t.first*(t.second.getD 1)

/-- Evaluate degree1 or degree2 actual row term. A winding term is
only uniformly bounded, never replaced by a small plaquette. -/
theorem term_bound (t:RowTerm) (ε B:ℝ) (hε:0≤ε) (hε1:ε≤1) (hB:1≤B)
    (hf:‖t.first‖≤ (if t.winding then B else ε))
    (hs:∀ z,t.second=some z→‖z‖≤ (if t.winding then B else ε)):
    ‖t.val‖≤‖t.coef‖*(if t.winding then B^2 else ε):=by
  unfold RowTerm.val
  rw [norm_mul,norm_mul]
  by_cases h:t.winding=true
  · simp only [h,if_true] at hf hs ⊢
    have hb:‖t.second.getD 1‖≤B:=by
      cases he:t.second
      · simpa [he] using hB
      · simpa [he] using hs _ he
    calc
      _≤‖t.coef‖*B*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left hf (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
      _=_:=by ring
  · have hh:t.winding=false:=Bool.eq_false_iff.mpr h
    simp only [hh,Bool.false_eq_true,if_false] at hf hs ⊢
    have hb:‖t.second.getD 1‖≤1:=by
      cases he:t.second
      · simp [he]
      · simpa [he] using (hs _ he).trans hε1
    calc
      _≤‖t.coef‖*ε*1:=mul_le_mul
        (mul_le_mul_of_nonneg_left hf (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
      _=_:=mul_one _

theorem term_weighted (t:RowTerm) (ε B a:ℝ) (n:ℕ) (hε:0≤ε) (hε1:ε≤1) (hB:1≤B) (ha:0≤a)
    (hf:‖t.first‖≤ (if t.winding then B else ε))
    (hs:∀ z,t.second=some z→‖z‖≤ (if t.winding then B else ε))
    (hw:t.winding=true→n≤t.radius):
    ‖t.val‖≤(‖t.coef‖*Real.exp (a*t.radius))*(ε+B^2*Real.exp (-a*n)):=by
  have ht:=term_bound t ε B hε hε1 hB hf hs
  apply ht.trans
  by_cases h:t.winding=true
  · simp only [h,if_true]
    have hR:1≤Real.exp (a*t.radius)*Real.exp (-a*n):=by
      rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hh:(n:ℝ)≤t.radius:=by exact_mod_cast hw h
      linarith [mul_le_mul_of_nonneg_left hh ha]
    have hterm:‖t.coef‖*B^2≤‖t.coef‖*B^2*(Real.exp (a*t.radius)*Real.exp (-a*n)):=by
      nth_rw 1 [←mul_one (‖t.coef‖*B^2)]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    have hnon:0≤‖t.coef‖*Real.exp (a*t.radius)*ε:=by positivity
    nlinarith
  · have hh:t.winding=false:=Bool.eq_false_iff.mpr h
    simp only [hh,Bool.false_eq_true,if_false]
    have hR:1≤Real.exp (a*t.radius):=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by positivity)
    have hterm:‖t.coef‖*ε≤‖t.coef‖*ε*Real.exp (a*t.radius):=by
      nth_rw 1 [←mul_one (‖t.coef‖*ε)]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    have hnon:0≤‖t.coef‖*Real.exp (a*t.radius)*(B^2*Real.exp (-a*n)):=by positivity
    nlinarith

def stationaryRows (R:I→I→Finset α) (t:I→I→α→RowTerm):Matrix I I ℂ:=
  fun i j=>∑ l∈R i j,(t i j l).val

theorem stationaryRows_row (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (R:I→I→Finset α) (t:I→I→α→RowTerm)
    (ε B a A:ℝ) (n:ℕ) (hε:0≤ε) (hε1:ε≤1) (hB:1≤B) (ha:0≤a)
    (hf:∀ i j l,‖(t i j l).first‖≤ (if (t i j l).winding then B else ε))
    (hs:∀ i j l z,(t i j l).second=some z→‖z‖≤ (if (t i j l).winding then B else ε))
    (hwind:∀ i j l,(t i j l).winding=true→n≤(t i j l).radius)
    (hA:∀ i,∑ j,w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius)≤A) :
    rowBound w (stationaryRows R t) (A*(ε+B^2*Real.exp (-a*n))):=by
  intro i
  let D:=ε+B^2*Real.exp (-a*n)
  have hD:0≤D:=by dsimp [D];positivity
  calc
    _≤∑ j,w i j*∑ l∈R i j,‖(t i j l).val‖:=Finset.sum_le_sum
      (fun j _=>mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i j))
    _≤∑ j,w i j*∑ l∈R i j,(‖(t i j l).coef‖*Real.exp (a*(t i j l).radius))*D:=by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw i j)
      exact Finset.sum_le_sum (fun l _=>term_weighted _ ε B a n hε hε1 hB ha (hf i j l) (hs i j l) (hwind i j l))
    _=(∑ j,w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius))*D:=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_mul]
      ring
    _≤_:=mul_le_mul_of_nonneg_right (hA i) hD

theorem stationaryRows_col (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (R:I→I→Finset α) (t:I→I→α→RowTerm)
    (ε B a A:ℝ) (n:ℕ) (hε:0≤ε) (hε1:ε≤1) (hB:1≤B) (ha:0≤a)
    (hf:∀ i j l,‖(t i j l).first‖≤ (if (t i j l).winding then B else ε))
    (hs:∀ i j l z,(t i j l).second=some z→‖z‖≤ (if (t i j l).winding then B else ε))
    (hwind:∀ i j l,(t i j l).winding=true→n≤(t i j l).radius)
    (hA:∀ j,∑ i,w i j*∑ l∈R i j,‖(t i j l).coef‖*Real.exp (a*(t i j l).radius)≤A) :
    colBound w (stationaryRows R t) (A*(ε+B^2*Real.exp (-a*n))):=by
  intro j
  exact stationaryRows_row (fun i j=>w j i) (fun i j=>hw j i)
    (fun i j=>R j i) (fun i j=>t j i) ε B a A n hε hε1 hB ha
    (fun i j=>hf j i) (fun i j=>hs j i) (fun i j=>hwind j i) hA j

end
end XuGap.ActualNativeStationaryRows
#print axioms XuGap.ActualNativeStationaryRows.term_bound
#print axioms XuGap.ActualNativeStationaryRows.term_weighted
#print axioms XuGap.ActualNativeStationaryRows.stationaryRows_row
#print axioms XuGap.ActualNativeStationaryRows.stationaryRows_col
