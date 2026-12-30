import XuGap.WardTaperSplit

/-!
# Only the raised positive profile needs to be invertible
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem null_right {A : Matrix I I ℂ}
    (h : ∀ W : Matrix I I ℂ, A*W = 0 → W = 0) : IsUnit A.det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let W : Matrix I I ℂ := Matrix.of fun i _ => v i
  have hw : A*W = 0 := by
    ext i j
    exact congrFun hz i
  apply hv
  funext i
  exact congrArg (fun t : Matrix I I ℂ => t i i) (h W hw)

omit [DecidableEq I] in
theorem pair_zero {Z V : Matrix I I ℂ} (h : Zᴴ*Z + Zᴴ*Z + (Vᴴ*V+Vᴴ*V) = 0) :
    Z = 0 := by
  have ht := congrArg (fun A : Matrix I I ℂ => A.trace.re) h
  simp only [Matrix.trace_add,Complex.add_re,Matrix.trace_zero,Complex.zero_re] at ht
  apply energy_null
  rw [← energy_adjoint Z]
  have hn := energy_nn Vᴴ
  simp only [energy, Matrix.conjTranspose_conjTranspose] at hn ⊢
  linarith only [ht,hn]

theorem raised_unit {R S L O : Matrix I I ℂ} (ho : circle O) (hl : Lᴴ = L)
    (hr : R = 1-Sᴴ*S) (hL : IsUnit L.det) : IsUnit (raised R L O).det := by
  apply null_right
  intro W hw
  have he := split (W := W) (D := 0) ho hl hr (hw.trans (Matrix.mul_zero _).symm)
  simp only [zero_sub,Matrix.conjTranspose_neg,neg_mul_neg,Matrix.conjTranspose_zero,
    Matrix.zero_mul] at he
  have hz := pair_zero he
  have hg : O * W = 0 := by
    have ht := congrArg (L⁻¹ * ·) hz
    change L⁻¹ * (L * (O * W)) = L⁻¹ * 0 at ht
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul L hL,Matrix.one_mul,Matrix.mul_zero] at ht
    exact ht
  rw [raised,base,Matrix.sub_mul, Matrix.one_mul,Matrix.mul_assoc,hg,Matrix.mul_zero,sub_zero] at hw
  exact hw

#print axioms XuGap.WardTaper.null_right
#print axioms XuGap.WardTaper.pair_zero
#print axioms XuGap.WardTaper.raised_unit

end XuGap.WardTaper
