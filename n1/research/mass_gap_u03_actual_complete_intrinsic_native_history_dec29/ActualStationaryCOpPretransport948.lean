import XuGap.ActualNativeColorMatrix
import XuGap.ActualStationaryNativeRoster948
import XuGap.ActualStationaryCountableNative948

/-! Same actual original Hilbert-space color-spin COp block,
not a different matrix norm. The pinned colorEntry receiver supplies
the exact slot bound on the original continuous-linear-map norm. -/
noncomputable section
namespace XuGap.ActualStationaryCOpPretransport948
open scoped Matrix BigOperators
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeQColor
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryCountableNative948
variable {n:ℕ} {M L R:Type*}
local notation "Index" => FullIndex n
local notation "Blocks" => Site n → Site n → (L ⊕ R) → COp

def actualZ (F:Blocks) (i j:Index) (l:L⊕R):ℂ :=
  ((‖F i.1 j.1 l‖:ℝ):ℂ)

def actualR (r:Site n→Site n→L⊕R→ℕ) (i j:Index) (l:L⊕R):ℕ :=
  r i.1 j.1 l

theorem actual_COp_entry (U F V:COp) (i j:CIndex)
    (hU:‖U‖≤1) (hV:‖V‖≤1):‖colorEntry (U*F*V) i j‖≤‖F‖ := by
  calc
    _≤‖U*F*V‖:=colorEntry_norm _ _ _
    _≤‖U*F‖*‖V‖:=norm_mul_le _ _
    _≤(‖U‖*‖F‖)*‖V‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤(1*‖F‖)*1:=mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hV
      (norm_nonneg _) (by positivity)
    _=_:=by ring

theorem actual_COp_native_coef
    (A:Family Index M L 1) (B:Family Index M R 2) (u:M→ℂ)
    (F U V:Blocks) (r:Site n→Site n→L⊕R→ℕ) (w:Index→Index→L⊕R→Bool)
    (hU:∀ x y l,‖U x y l‖≤1) (hV:∀ x y l,‖V x y l‖≤1)
    (hReg:∀ i j l,(nativeTerm A B u (actualR r) w i j l).coef =
      colorEntry (U i.1 j.1 l*F i.1 j.1 l*V i.1 j.1 l) i.2 j.2) :
    ∀ i j l,‖(nativeTerm A B u (actualR r) w i j l).coef‖≤‖actualZ F i j l‖ := by
  intro i j l
  rw [hReg]
  unfold actualZ
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact actual_COp_entry _ _ _ _ _ (hU i.1 j.1 l) (hV i.1 j.1 l)

variable [NeZero n]
theorem actual_COp_row_count (F:Blocks) (r:Site n→Site n→L⊕R→ℕ) (a:ℝ) (i:Index) :
    (∑ j:Index,∑' l,rootedCost a (actualZ F i j l) (actualR r i j l)) =
    12*(∑ y:Site n,∑' l,‖F i.1 y l‖*((1+(r i.1 y l:ℝ))*Real.exp (a*r i.1 y l))) := by
  rw [Fintype.sum_prod_type]
  simp only [actualZ,actualR,rootedCost,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h:Fintype.card CIndex=12:=by decide
  rw [h]
  norm_num
  rw [Finset.mul_sum]

theorem actual_COp_col_count (F:Blocks) (r:Site n→Site n→L⊕R→ℕ) (a:ℝ) (j:Index) :
    (∑ i:Index,∑' l,rootedCost a (actualZ F i j l) (actualR r i j l)) =
    12*(∑ x:Site n,∑' l,‖F x j.1 l‖*((1+(r x j.1 l:ℝ))*Real.exp (a*r x j.1 l))) := by
  rw [Fintype.sum_prod_type]
  simp only [actualZ,actualR,rootedCost,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h:Fintype.card CIndex=12:=by decide
  rw [h]
  norm_num
  rw [Finset.mul_sum]

end XuGap.ActualStationaryCOpPretransport948
end

#print axioms XuGap.ActualStationaryCOpPretransport948.actual_COp_entry
#print axioms XuGap.ActualStationaryCOpPretransport948.actual_COp_native_coef
#print axioms XuGap.ActualStationaryCOpPretransport948.actual_COp_row_count
#print axioms XuGap.ActualStationaryCOpPretransport948.actual_COp_col_count
