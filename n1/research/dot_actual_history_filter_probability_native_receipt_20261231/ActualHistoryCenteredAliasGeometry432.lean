import ActualHistoryAliasSineScale432
import ActualHistoryCumulativeAliasDigit432

/-! Exact centered odd ordinary digit geometry and normalized
real-coordinate lower bounds. Special hard2 aliases treated
separately, never through this centered odd statement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistAliasRealOffset432 (P:ℕ)(l:HistAlias P)(i:Fin 4):ℝ:=
  ((actualHistAliasOffset432 P l i:ℤ):ℝ)

theorem actualHistAliasRe432 (P:ℕ)(p:HistMomentum)(l:HistAlias P)(i:Fin 4):
    (histAliasMomentum P p l i).re=
      ((p i).re+2*Real.pi*actualHistAliasRealOffset432 P l i)/(P:ℝ):=by
  have hoff : ((actualHistAliasOffset432 P l i : ℤ) : ℝ) =
      ((l i).val : ℝ) - (((P-1)/2 : ℕ) : ℝ) := by
    unfold actualHistAliasOffset432
    simp only [Int.cast_sub, Int.cast_natCast]
  rw [histAliasMomentum,actualHistAliasRealOffset432,hoff]
  simp only [Complex.div_natCast_re, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, sub_self, mul_zero, sub_zero]
  norm_cast
  simp only [mul_zero,sub_zero]

theorem actualHistAliasOffsetBound432 (P:ℕ)(hP:P%2=1)(l:HistAlias P)(i:Fin 4):
    |actualHistAliasRealOffset432 P l i|≤(P-1:ℝ)/2:=by
  have hC:P=2*((P-1)/2)+1:=by omega
  have hD:-( ((P-1)/2:ℕ):ℤ)≤actualHistAliasOffset432 P l i ∧
      actualHistAliasOffset432 P l i≤(((P-1)/2:ℕ):ℤ):=by
    unfold actualHistAliasOffset432
    omega
  have hc:((P:ℝ))=2*(((P-1)/2:ℕ):ℝ)+1:=by exact_mod_cast hC
  have hDreal:-( (((P-1)/2:ℕ):ℝ))≤actualHistAliasRealOffset432 P l i ∧
      actualHistAliasRealOffset432 P l i≤(((P-1)/2:ℕ):ℝ):=by
    unfold actualHistAliasRealOffset432
    constructor
    · exact_mod_cast hD.1
    · have hh : ((actualHistAliasOffset432 P l i : ℤ):ℝ) ≤
          (((((P-1)/2:ℕ):ℤ)):ℝ) := Int.cast_le.mpr hD.2
      simpa only [Int.cast_natCast] using hh
  exact abs_le.mpr ⟨by linarith [hDreal.1],by linarith [hDreal.2]⟩

theorem actualHistAliasOffsetNonzero432 (P:ℕ)(l:HistAlias P)(i:Fin 4)
    (h:actualHistAliasRealOffset432 P l i≠0):
    1≤|actualHistAliasRealOffset432 P l i|:=by
  have hZ:actualHistAliasOffset432 P l i≠0:=by
    intro he
    exact h (by rw [actualHistAliasRealOffset432,he,Int.cast_zero])
  have hZ1:(1:ℤ)≤|actualHistAliasOffset432 P l i|:=by
    by_cases hz:0≤actualHistAliasOffset432 P l i
    · rw [abs_of_nonneg hz]; omega
    · rw [abs_of_neg (lt_of_not_ge hz)]; omega
  unfold actualHistAliasRealOffset432
  exact_mod_cast hZ1

theorem actualHistAliasRealUpper432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)(hp:|(p i).re|≤3*Real.pi/2):
    |(histAliasMomentum P p l i).re|≤3*Real.pi/2:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  rw [actualHistAliasRe432,abs_div,abs_of_pos hPr]
  apply (div_le_iff₀ hPr).mpr
  have hpi:0<Real.pi:=Real.pi_pos
  calc
    _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 P l i|:=abs_add_le _ _
    _≤3*Real.pi/2+2*Real.pi*((P-1:ℝ)/2):=by
      rw [abs_mul,abs_of_nonneg (by linarith : 0≤2*Real.pi)]
      exact add_le_add hp (mul_le_mul_of_nonneg_left
        (actualHistAliasOffsetBound432 P hP l i) (by positivity))
    _≤3*Real.pi/2*(P:ℝ):=by
      have h:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
      nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr h)]

theorem actualHistAliasRealLower432 (P:ℕ)(hP:P%2=1)
    (p:HistMomentum)(l:HistAlias P)(i:Fin 4)
    (hp:|(p i).re|≤3*Real.pi/2)(hl:actualHistAliasRealOffset432 P l i≠0):
    (Real.pi/4)*(1+|actualHistAliasRealOffset432 P l i|)/(P:ℝ)≤
      |(histAliasMomentum P p l i).re|:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  let d:=actualHistAliasRealOffset432 P l i
  have hd:1≤|d|:=actualHistAliasOffsetNonzero432 P l i hl
  have hpi:0<Real.pi:=Real.pi_pos
  rw [actualHistAliasRe432,abs_div,abs_of_pos hPr]
  apply div_le_div_of_nonneg_right _ hPr.le
  change (Real.pi/4)*(1+|d|)≤|(p i).re+2*Real.pi*d|
  have htri:|2*Real.pi*d|≤|(p i).re+2*Real.pi*d|+|(p i).re|:=by
    calc
      _=|((p i).re+2*Real.pi*d)-(p i).re|:=by ring_nf
      _≤_:=abs_sub _ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)] at htri
  nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hd)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAliasRealLower432
