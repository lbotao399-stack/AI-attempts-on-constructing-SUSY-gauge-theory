import XuGap.ApproxAlgebra
import XuGap.CompactProduct

/-!
# Complete two-index table for a polynomial in local smears

All matrix entries come from the same compact polynomial. The two
frequency intervals and both translations use the same spectrum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) {m : ℕ} {C : ℝ}

def CoreField.atTime (t : ℝ) : CoreField S.resolution.smooth :=
  (S.shiftSymmetry (scaledPosition e t 0)).map A

omit [CompleteSpace H] in
theorem CoreField.atTime_zero : A.atTime e 0 = A := by
  have h : scaledPosition e 0 0 = 0 := by
    change (e:ℝ)⁻¹ • jointVector 0 = 0
    simp
  have hs : (S.shiftSymmetry 0).V = LinearEquiv.refl ℂ _ := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change S.move 0 x = (x:H)
    rw [S.move_zero]
    rfl
  rw [atTime,h,CoreSymmetry.map]
  simp only [hs]
  rfl

def polynomialTable (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H) :
    SliceTable H :=
  fun j k t => S.sliceWave e j t 0 * D (1+↑(j+k:ℕ)) * S.sliceWave e k (-t) 0

omit [CompleteSpace H] in
theorem polynomialOrbit {D : ℝ → H →L[ℂ] H} (h : SliceGrowth D m C) :
    SliceOrbit S e (polynomialTable S e D) m C where
  nonneg := h.nonneg
  bound j k t := by
    simpa [polynomialTable,add_assoc] using
      (block_norm _ (D (1+↑(j+k:ℕ))) _ (S.slice_contract e j t 0)
        (S.slice_contract e k (-t) 0)).trans (h.poly (j+k))
  left j k t := by
    rw [polynomialTable,← mul_assoc,← mul_assoc,S.slice_select]
  orbit j k t := by
    simp only [clockMotion,polynomialTable,neg_zero]
    rw [S.slice_clock e j t 0,S.slice_clock_right e k (-t) 0]
    simp only [mul_assoc]

theorem CoreField.table_element (j k : ℕ) (t : ℝ) (u v : H) :
    ⟪u,polynomialTable S e (A.corner e) j k t v⟫_ℂ =
      ⟪(S.sliceInput e j u : H),((A.atTime e t).act (S.sliceInput e k v) : H)⟫_ℂ := by
  have he := e.property.1.le
  have hj : (1+(j:ℝ))*e ≤ (1+↑(j+k:ℕ))*e :=
    mul_le_mul_of_nonneg_right (by simp) he
  have hk : (1+(k:ℝ))*e ≤ (1+↑(j+k:ℕ))*e :=
    mul_le_mul_of_nonneg_right (by simp) he
  rw [polynomialTable,S.slice_as_left,S.slice_as_move e k,show scaledPosition e (-t) 0 = -scaledPosition e t 0 by
      simpa using scaledPosition_neg e t 0]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← (S.rescale e).band_self,show ∀ a b : H,
      ⟪a,S.move (scaledPosition e t 0) b⟫_ℂ = ⟪S.move (-(scaledPosition e t 0)) a,b⟫_ℂ by
        intros; rw [S.move_inner,neg_neg],
    A.corner_value,S.cut_move_band _ _ _ _ hj,S.cut_move_band _ _ _ _ hk]
  change ⟪S.move _ _,_⟫_ℂ = ⟪_,S.move _ _⟫_ℂ
  rw [S.move_inner,neg_neg]
  rfl

#print axioms XuGap.CoreField.atTime_zero
#print axioms XuGap.polynomialOrbit
#print axioms XuGap.CoreField.table_element

end XuGap
