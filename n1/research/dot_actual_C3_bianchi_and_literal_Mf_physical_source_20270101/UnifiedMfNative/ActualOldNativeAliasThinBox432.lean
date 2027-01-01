import ActualHistoryCenteredAliasGeometry432
import ActualHistoryCompactBoxCore432
import Mathlib.Analysis.Real.Pi.Bounds

/-! True ordinary odd centered aliases preserve the actual
same thinner complex box, including original real and
imaginary coordinates. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section

theorem actualOldNativeAliasThinBox432 (L:ℕ)(hL:L%2=1)(w:ℝ)(hw:0<w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias L):
    histAliasMomentum L p l∈actualHistoryComplexBox432 w:=by
  have hLn:0<L:=by omega
  have hLr:0<(L:ℝ):=by exact_mod_cast hLn
  have hL1:(1:ℝ)≤L:=by exact_mod_cast (show 1≤L by omega)
  intro i
  constructor
  · rw [actualHistAliasRe432,abs_div,abs_of_pos hLr]
    apply (div_lt_iff₀ hLr).mpr
    calc
      _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 L l i|:=abs_add_le _ _
      _<Real.pi+w+2*Real.pi*((L-1:ℝ)/2):=by
        rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        exact add_lt_add_of_lt_of_le (hp i).1
          (mul_le_mul_of_nonneg_left (actualHistAliasOffsetBound432 L hL l i) (by positivity))
      _≤_:=by nlinarith
  · rw [actualHistAliasImag432 L hLn p l i,abs_div,abs_of_pos hLr]
    apply (div_lt_iff₀ hLr).mpr
    exact (hp i).2.trans_le (by nlinarith)

theorem actualOldNativeThinBoxMono432(u v:ℝ)(h:u≤v)(p:HistMomentum)
    (hp:p∈actualHistoryComplexBox432 u):
    p∈actualHistoryComplexBox432 v:=by
  intro i
  exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le h⟩

theorem actualOldNativeThinBoxNorm432(w:ℝ)(hw:w≤1/100)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(i:Fin 4):
    ‖p i‖≤6:=by
  rw [show p i=((p i).re:ℂ)+Complex.I*((p i).im:ℂ) by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [(hp i).1,(hp i).2,Real.pi_lt_four]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasThinBox432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeThinBoxMono432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeThinBoxNorm432
