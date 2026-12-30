import XuGap.WardTaperAmplitude

/-!
# Determinant monotonicity for arbitrary positive increments
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem contract {T Z V : Matrix I I ℂ}
    (he : Tᴴ*T + Zᴴ*Z + (Vᴴ*V+Vᴴ*V) = 1) : ‖T.det‖ ≤ 1 := by
  have hg := compression 1 0 _ _ _ he
  have h1 : energy (1 : Matrix I I ℂ) = Fintype.card I := by simp [energy]
  have h0 : energy (0 : Matrix I I ℂ) = 0 := by simp [energy]
  rw [Matrix.one_mul,Matrix.zero_mul,add_zero,h1,h0,add_zero] at hg
  have h := (volume T).trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hg))
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one (by simpa only [one_pow] using h)

theorem raise_mono {R S L O : Matrix I I ℂ}
    (ho : circle O) (hl : Lᴴ=L) (hr : R=1-Sᴴ*S) (hL : IsUnit L.det) :
    ‖(base R O).det‖ ≤ ‖(raised R L O).det‖ := by
  let W := (raised R L O)⁻¹ * L
  have hw : raised R L O * W = L := by
    unfold W
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (raised_unit ho hl hr hL),Matrix.one_mul]
  have hs := split (D := 1) ho hl hr (hw.trans (Matrix.mul_one _).symm)
  rw [Matrix.conjTranspose_one,Matrix.one_mul] at hs
  have he : base R O * W = L*(1-L*(O*W)) := by
    have hx : base R O = raised R L O - L*L*O := by
      rw [raised,base,base]
      noncomm_ring
    rw [hx,Matrix.sub_mul,hw]
    noncomm_ring
  rw [volume_transport hw hL he,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (contract hs)

#print axioms XuGap.WardTaper.contract
#print axioms XuGap.WardTaper.raise_mono

end XuGap.WardTaper
