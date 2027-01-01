import ActualOldNativeTMetricGramEntryBound432
import ActualOldNativeFstarUniformAnalytic432

/-! Actual Fstar finite matrix cap before L: true corrected
Gram already pays its literal L^4 factor by both L^-2 aliases.
The outgoing metric product has only 6^2 intermediate entries. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldNativeFstarUniformConstant432(J K:ℕ)(κmin σ σ' w:ℝ):ℝ:=
  let T:=actualOldNativeTUniformConstant432 J K κmin w
  let H:=actualOldHistUniformModifiedInvEntryConst432 J κmin σ
  let U:=actualOldHistUniformModifiedInvEntryConst432 K κmin σ'
  let V:=actualOldHistUniformModifiedEntryUpper432 K κmin σ'
  let D:=2*(Real.exp w+1)
  36*V^2*(U+36*T^2*H*(∑' z:ℤ,actualHistIntegerWeight432 z)^4+4*D^2/κmin)

theorem actualOldNativeFstarFiniteEntryBound432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(B U V D κmin:ℝ)
    (hB:0≤B)(hU:0≤U)(hV:0≤V)(hD:0≤D)(hmin:0<κmin)(hκ:κmin≤step.κ)
    (hGram:∀i j,‖actualTMetricGram S step row p i j‖≤B)
    (hInv:∀i j,‖actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p i j‖≤U)
    (hHo:∀i j,‖actualModifiedH (actualOrdinaryPoleStep S step) row.σout p i j‖≤V)
    (h1:∀i j,‖histD1 p i j‖≤D)(h2:∀i j,‖histD1star p i j‖≤D)
    (a b:HistTwo):
    ‖actualOrdinaryFstar S step row p a b‖≤36*V^2*(U+B+4*D^2/κmin):=by
  let Z:=U+B+4*D^2/κmin
  have hZ:0≤Z:=by unfold Z;positivity
  have hDp:=actualOldNativeMfMatMulEntryBound432 (histD1 p) (histD1star p) D D hD hD h1 h2
  have hκp:0<step.κ:=hmin.trans_le hκ
  have hκinv:‖(step.κ:ℂ)⁻¹‖≤κmin⁻¹:=by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκp]
    exact (inv_le_inv₀ hκp hmin).mpr hκ
  have hZp:∀i j,‖actualOrdinaryZstar S step row p i j‖≤Z:=by
    intro i j
    unfold actualOrdinaryZstar
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      _≤‖actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p i j-actualTMetricGram S step row p i j‖+
          ‖(step.κ:ℂ)⁻¹*(histD1 p*histD1star p) i j‖:=norm_sub_le _ _
      _≤U+B+κmin⁻¹*((Fintype.card (Fin 4):ℝ)*D*D):=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hInv i j) (hGram i j)))
          (by rw [norm_mul];exact mul_le_mul hκinv (hDp i j) (norm_nonneg _) (by positivity))
      _=Z:=by unfold Z;norm_num;ring
  let Ho:=actualModifiedH (actualOrdinaryPoleStep S step) row.σout p
  have hFirst:=actualOldNativeMfMatMulEntryBound432 Ho (actualOrdinaryZstar S step row p)
    V Z hV hZ hHo hZp
  have hSecond:=actualOldNativeMfMatMulEntryBound432 (Ho*actualOrdinaryZstar S step row p) Ho
    ((Fintype.card HistTwo:ℝ)*V*Z) V
      (mul_nonneg (mul_nonneg (by positivity) hV) hZ) hV hFirst hHo a b
  have hc:Fintype.card HistTwo=6:=by decide
  exact hSecond.trans_eq (by rw [hc];unfold Z;norm_num;ring)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarFiniteEntryBound432
