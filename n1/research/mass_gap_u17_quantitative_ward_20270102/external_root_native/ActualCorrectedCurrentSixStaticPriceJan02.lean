import B7ActualOldAnalyticPairedRawEnergy432
import ActualCorrectedShortCurrentStaticBoundJan02
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Explicit compact analytic six-row price from the true numerical
source. It uses the original copied M,N, held E', physical coefficients
and a positive bound for actual raw eAll; no arbitrary scalar price.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Rows F B C K)(e:InputRow F B→ℝ)

def actualStaticPullPriceJan02(i:InputRow F B):ℝ:=
  ∑j:CC C,|D.M i j|*|D.coarse j|
def actualStaticMismatchPriceJan02(j:CC C):ℝ:=
  ∑i:InputRow F B,|D.M i j|*e i
def actualStaticComplementPriceJan02(k:K):ℝ:=
  ∑j:CC C,|D.N k j|*|D.coarse j|
def actualStaticDefectPriceJan02(j:CC C):ℝ:=
  ∑l:CC C,|defectMatrix D j l|*|D.coarse l|

/-- Six numbered parent cases of the existing unmasked worker.
The only varying fine/noise quantities use the common positive
e price. All held coefficients are literal. -/
def actualStaticAnalyticRawPriceJan02:RawRow F B C K→ℝ
  | .inl p=>2*|D.cd|+(∑ c:Fin 3,(e (.inl (p,1,c)))^2)/2+
      (∑i:Fin 2,∑c:Fin 3,actualStaticPullPriceJan02 D (.inl (p,i,c))*e (.inl (p,i,c)))+
      (∑i:Fin 2,∑c:Fin 3,(actualStaticPullPriceJan02 D (.inl (p,i,c)))^2)/2
  | .inr (.inl b)=>2*|D.κ|+
      (∑c:Fin 3,actualStaticPullPriceJan02 D (.inr (b,c))*e (.inr (b,c)))+
      (∑c:Fin 3,(actualStaticPullPriceJan02 D (.inr (b,c)))^2)/2
  | .inr (.inr (.inl q))=>
      (|D.cdc|*(D.rc q)^2)/2+
      (∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2))+
      (∑c:Fin 3,(D.coarse (q,1,c))^2)/2
  | .inr (.inr (.inr (.inl q)))=>
      ∑i:Fin 2,∑c:Fin 3,|D.coarse (q,i,c)|*
        (actualStaticMismatchPriceJan02 D e (q,i,c)+|D.coarse (q,i,c)|)
  | .inr (.inr (.inr (.inr (.inl k))))=>(actualStaticComplementPriceJan02 D k)^2/2
  | .inr (.inr (.inr (.inr (.inr q))))=>
      (∑i:Fin 2,∑c:Fin 3,|D.coarse (q,i,c)|*actualStaticDefectPriceJan02 D (q,i,c))/2

theorem actualStaticPullAbsJan02(i:InputRow F B):
    |actualOldAnalyticPull432 D i|≤actualStaticPullPriceJan02 D i:=by
  unfold actualOldAnalyticPull432 actualStaticPullPriceJan02 Matrix.mulVec dotProduct
  simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun j:CC C=>D.M i j*D.coarse j) Finset.univ)

theorem actualStaticMismatchAbsJan02
    (he:∀i,|eAll D i|≤e i)(j:CC C):
    |(D.Mᵀ *ᵥ eAll D) j|≤actualStaticMismatchPriceJan02 D e j:=by
  unfold actualStaticMismatchPriceJan02 Matrix.mulVec dotProduct
  calc
    _≤∑i:InputRow F B,|(D.Mᵀ) j i*eAll D i|:=Finset.abs_sum_le_sum_abs _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem actualStaticComplAbsJan02(k:K):
    |actualOldAnalyticCompl432 D k|≤actualStaticComplementPriceJan02 D k:=by
  unfold actualOldAnalyticCompl432 actualStaticComplementPriceJan02 Matrix.mulVec dotProduct
  simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun j:CC C=>D.N k j*D.coarse j) Finset.univ)

theorem actualStaticDefectAbsJan02(j:CC C):
    |(defectMatrix D *ᵥ D.coarse) j|≤actualStaticDefectPriceJan02 D j:=by
  unfold actualStaticDefectPriceJan02 Matrix.mulVec dotProduct
  simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun l:CC C=>defectMatrix D j l*D.coarse l) Finset.univ)

/-- Exact tested algebra uses no selector or smoothness. Each
raw coordinate envelope is evaluated on the actual numbered
InputRow, not a full-volume denominator. -/
theorem actualStaticAnalyticRawBoundJan02
    (he:∀i,|eAll D i|≤e i)(hr:∀p,|D.r p|≤2)(hn:∀b,|D.n b|≤2)
    (p:RawRow F B C K):
    |actualOldAnalyticRawValue432 D p|≤actualStaticAnalyticRawPriceJan02 D e p:=by
  have hsq:∀i,(eAll D i)^2≤(e i)^2:=by
    intro i
    nlinarith [he i, abs_nonneg (eAll D i), sq_abs (eAll D i)]
  have hpsq:∀i,(actualOldAnalyticPull432 D i)^2≤(actualStaticPullPriceJan02 D i)^2:=by
    intro i
    nlinarith [actualStaticPullAbsJan02 D i,abs_nonneg (actualOldAnalyticPull432 D i),
      sq_abs (actualOldAnalyticPull432 D i)]
  have hcross:∀i,|actualOldAnalyticPull432 D i * eAll D i|≤actualStaticPullPriceJan02 D i * e i:=by
    intro i
    rw [abs_mul]
    exact mul_le_mul (actualStaticPullAbsJan02 D i) (he i) (abs_nonneg _) ((abs_nonneg _).trans (actualStaticPullAbsJan02 D i))
  rcases p with p|b|q|q|k|q
  · have hb:|D.cd*(D.r p)^2/2|≤2*|D.cd|:=by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _)]
      norm_num
      have hsq':(D.r p)^2≤4:=by nlinarith [hr p,abs_nonneg (D.r p),sq_abs (D.r p)]
      nlinarith [mul_le_mul_of_nonneg_left hsq' (abs_nonneg D.cd)]
    have hf: (∑c:Fin 3,(D.fine (p,1,c))^2)/2 ≤ (∑c:Fin 3,(e (.inl (p,1,c)))^2)/2:=by
      gcongr
      exact hsq (.inl (p,1,c))
    have hp: (∑i:Fin 2,∑c:Fin 3,(actualOldAnalyticPull432 D (.inl (p,i,c)))^2)/2
        ≤ (∑i:Fin 2,∑c:Fin 3,(actualStaticPullPriceJan02 D (.inl (p,i,c)))^2)/2:=by
      gcongr
      exact hpsq (.inl (p,i,c))
    have hx:|∑i:Fin 2,∑c:Fin 3,actualOldAnalyticPull432 D (.inl (p,i,c))*D.fine (p,i,c)|
        ≤ ∑i:Fin 2,∑c:Fin 3,actualStaticPullPriceJan02 D (.inl (p,i,c))*e (.inl (p,i,c)):=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun c _=>hcross (.inl (p,i,c))
    unfold actualOldAnalyticRawValue432 actualOldAnalyticFineBase432 actualStaticAnalyticRawPriceJan02
    calc
      _≤|D.cd*(D.r p)^2/2|+(∑c:Fin 3,(D.fine (p,1,c))^2)/2+
          |∑i:Fin 2,∑c:Fin 3,actualOldAnalyticPull432 D (.inl (p,i,c))*D.fine (p,i,c)|+
          (∑i:Fin 2,∑c:Fin 3,(actualOldAnalyticPull432 D (.inl (p,i,c)))^2)/2:=by
        apply (abs_add_le _ _).trans
        rw [abs_of_nonneg (by positivity:0≤(∑i:Fin 2,∑c:Fin 3,(actualOldAnalyticPull432 D (.inl (p,i,c)))^2)/2)]
        apply add_le_add_right
        apply (abs_sub_le _ _).trans
        exact add_le_add_right ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (by positivity:0≤(∑c:Fin 3,(D.fine (p,1,c))^2)/2)])) _
      _≤_:=by linarith
  · have hb:|D.κ*(D.n b)^2/2|≤2*|D.κ|:=by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _)]
      norm_num
      have hsq':(D.n b)^2≤4:=by nlinarith [hn b,abs_nonneg (D.n b),sq_abs (D.n b)]
      nlinarith [mul_le_mul_of_nonneg_left hsq' (abs_nonneg D.κ)]
    have hp:(∑c:Fin 3,(actualOldAnalyticPull432 D (.inr (b,c)))^2)/2≤
        (∑c:Fin 3,(actualStaticPullPriceJan02 D (.inr (b,c)))^2)/2:=by
      gcongr
      exact hpsq (.inr (b,c))
    have hx:|∑c:Fin 3,actualOldAnalyticPull432 D (.inr (b,c))*D.noise (b,c)|
        ≤ ∑c:Fin 3,actualStaticPullPriceJan02 D (.inr (b,c))*e (.inr (b,c)):=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _=>hcross (.inr (b,c)))
    unfold actualOldAnalyticRawValue432 noiseBase actualStaticAnalyticRawPriceJan02
    calc
      _≤|D.κ*(D.n b)^2/2|+|∑c:Fin 3,actualOldAnalyticPull432 D (.inr (b,c))*D.noise (b,c)|+
        (∑c:Fin 3,(actualOldAnalyticPull432 D (.inr (b,c)))^2)/2:=by
        apply (abs_add_le _ _).trans
        rw [abs_of_nonneg (by positivity:0≤(∑c:Fin 3,(actualOldAnalyticPull432 D (.inr (b,c)))^2)/2)]
        exact add_le_add_right (abs_sub_le _ _) _
      _≤_:=by linarith
  · -- Exact coarse direct cancellation leaves -cdc r^2/2 plus
    -- the original nonnegative row-square pieces; use a safe triangle.
    unfold actualOldAnalyticRawValue432 actualStaticAnalyticRawPriceJan02 actualOldAnalyticCoarseBase432
    have h0:0≤∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2:=by positivity
    have h1:0≤∑c:Fin 3,(D.coarse (q,1,c))^2:=by positivity
    have h2:|D.cdc*(D.rc q)^2/2|=|D.cdc|*(D.rc q)^2/2:=by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _)];norm_num
    simp only [←pow_two]
    calc
      _≤|((∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2)-
        (∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2)/2)|+
        |D.cdc*(D.rc q)^2/2+(∑c:Fin 3,(D.coarse (q,1,c))^2)/2|:=abs_sub_le _ _
      _≤_:=by
        rw [abs_of_nonneg (by linarith:0≤(∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2)-(∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2)/2)]
        have hh:=abs_add_le (D.cdc*(D.rc q)^2/2) ((∑c:Fin 3,(D.coarse (q,1,c))^2)/2)
        rw [h2,abs_of_nonneg (by positivity:0≤(∑c:Fin 3,(D.coarse (q,1,c))^2)/2)] at hh
        linarith
  · unfold actualOldAnalyticRawValue432 actualStaticAnalyticRawPriceJan02
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro c _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _).trans
      (add_le_add_right (actualStaticMismatchAbsJan02 D e he (q,i,c)) _)) (abs_nonneg _)
  · unfold actualOldAnalyticRawValue432 actualStaticAnalyticRawPriceJan02
    rw [abs_of_nonneg (by positivity)]
    have h:=actualStaticComplAbsJan02 D k
    nlinarith [abs_nonneg (actualOldAnalyticCompl432 D k),sq_abs (actualOldAnalyticCompl432 D k)]
  · unfold actualOldAnalyticRawValue432 actualStaticAnalyticRawPriceJan02
    rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    gcongr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro c _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (actualStaticDefectAbsJan02 D (q,i,c)) (abs_nonneg _)

section Grouped
variable {H:Type}[Fintype H]
variable (Ds:H→Rows F B C K)(w:H→ℝ)(selected:H→InputRow F B→Bool)
variable (eCap:H→InputRow F B→ℝ)(aCap:H→InputRow F B→ℝ)

def actualStaticNegativeAffinePriceJan02(h:H)(i:InputRow F B):ℝ:=
  if selected h i then (aCap h i)^2/2 else 0

def actualStaticGroupedRawPriceJan02(h:H)(p:RawRow F B C K):ℝ:=
  |w h|*actualStaticAnalyticRawPriceJan02 (Ds h) (eCap h) p+
    match p with
    | .inl f=>∑i:Fin 2,∑c:Fin 3,actualStaticNegativeAffinePriceJan02 selected aCap h (.inl (f,i,c))
    | .inr (.inl b)=>∑c:Fin 3,actualStaticNegativeAffinePriceJan02 selected aCap h (.inr (b,c))
    | .inr (.inr _)=>0

theorem actualStaticNegativeAffineBoundJan02(cur:H→InputRow F B→ℝ)
    (h:H)(i:InputRow F B)(ha:selected h i=true→|cur h i|≤aCap h i):
    |actualOldAffineNegValue432 selected cur h i|≤actualStaticNegativeAffinePriceJan02 selected aCap h i:=by
  unfold actualOldAffineNegValue432 actualStaticNegativeAffinePriceJan02
  split
  · rename_i hi
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have hh:=ha hi
    nlinarith [sq_abs (cur h i), abs_nonneg (cur h i)]
  · simp

theorem actualStaticGroupedRawBoundJan02(cur:H→InputRow F B→ℝ)(h:H)(p:RawRow F B C K)
    (he:∀i,|eAll (Ds h) i|≤eCap h i)(hr:∀p,|(Ds h).r p|≤2)(hn:∀b,|(Ds h).n b|≤2)
    (ha:∀i,(match p with
      | .inl f=>∃j c,i=.inl (f,j,c)
      | .inr (.inl b)=>∃c,i=.inr (b,c)
      | _=>False)→selected h i=true→|cur h i|≤aCap h i):
    |actualOldAnalyticPairedRawEnergy432 Ds w selected cur h p|≤
      actualStaticGroupedRawPriceJan02 Ds w selected eCap aCap h p:=by
  rcases p with f|b|q
  · have hp:=actualStaticAnalyticRawBoundJan02 (Ds h) (eCap h) he hr hn (.inl f)
    unfold actualOldAnalyticPairedRawEnergy432 actualStaticGroupedRawPriceJan02
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun c _=>actualStaticNegativeAffineBoundJan02 selected aCap cur h _ (ha _ ⟨i,c,rfl⟩)
  · have hp:=actualStaticAnalyticRawBoundJan02 (Ds h) (eCap h) he hr hn (.inr (.inl b))
    unfold actualOldAnalyticPairedRawEnergy432 actualStaticGroupedRawPriceJan02
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun c _=>actualStaticNegativeAffineBoundJan02 selected aCap cur h _ (ha _ ⟨c,rfl⟩)
  · have hp:=actualStaticAnalyticRawBoundJan02 (Ds h) (eCap h) he hr hn (.inr (.inr q))
    unfold actualOldAnalyticPairedRawEnergy432 actualStaticGroupedRawPriceJan02
    rw [abs_mul,add_zero]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
end Grouped

/-- Simple compact (not small-grade) price for one exponent.
The actual weak/tail source must retain sharper x exp(x) bounds. -/
def actualCurrentCompactMayerPriceJan02(x:ℝ):ℝ:=Real.exp x+1

theorem actualCurrentCompactMayerBoundJan02(x:ℂ)(B:ℝ)(hx:‖x‖≤B):
    ‖Complex.exp x-1‖≤actualCurrentCompactMayerPriceJan02 B:=by
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,norm_one]
  exact add_le_add_right (Real.exp_le_exp.mpr ((Complex.re_le_norm x).trans hx)) _

end Step17Source.Occupied.Marked
