import Paper.Partition

/-! Following Paper/Positivity.lean and Paper/Partition.lean, we show that
the normalized Gaussian integral is nonnegative for any operator of the
unitary average form with the two spin symmetries. -/

noncomputable section
namespace TargetReconstruction
open Matrix Paper
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

private def withMass (D : FieldOp N) (m : ℝ) : FieldOp N := m • 1 + (1-m) • D

private def pfRatio (D : FieldOp N) : ℂ :=
  pfaffian (pairs N) (onSpin chargeConj * D) / pfaffian (pairs N) (onSpin chargeConj)

private lemma pf_transform (D : FieldOp N)
    (h : onSpin realForm * D.map star = D * onSpin realForm) :
    star (pfaffian (pairs N) (onSpin chargeConj * D)) =
      det (onSpin (N:=N) realForm) * pfaffian (pairs N) (onSpin chargeConj * D) := by
  have j : onSpin (N:=N) realFormᵀ * onSpin realForm = 1 := by rw [spin_mul, real_unit, spin_one]
  have a : D.map star = onSpin realFormᵀ * D * onSpin realForm := by
    rw [mul_assoc, ← h, ← mul_assoc, j, one_mul]
  have g : (onSpin chargeConj * D).map star = (onSpin (N:=N) chargeConj).map star * D.map star :=
    (starRingEnd ℂ).mapMatrix.map_mul _ _
  rw [← pfaffian_conj, ← pfaffian_congr, g, spin_conj, charge_conj, a, spin_transpose,
    ← mul_assoc, ← mul_assoc, spin_mul, charge_real, ← spin_mul, mul_assoc (onSpin realFormᵀ)]

private lemma pf_real (D : FieldOp N)
    (h : onSpin realForm * D.map star = D * onSpin realForm) : (pfRatio D).im = 0 := by
  have b := pf_transform (1 : FieldOp N) (by
    rw [show (1 : FieldOp N).map star = 1 from (starRingEnd ℂ).mapMatrix.map_one, mul_one, one_mul])
  rw [mul_one] at b
  have d : det (onSpin (N:=N) realForm) ≠ 0 := by
    intro z
    rw [z, zero_mul] at b
    exact charge_ne (star_eq_zero.mp b)
  apply Complex.conj_eq_iff_im.mp
  change star (pfRatio D) = pfRatio D
  unfold pfRatio
  rw [star_div₀, pf_transform D h, b, mul_div_mul_left _ _ d]

private lemma mass_det_ne (V : FieldOp N) (a : star V * V = 1) {m : ℝ} (hm : 0 < m) :
    det (((1+m)/2) • (1 : FieldOp N) + ((1-m)/2) • V) ≠ 0 := by
  intro z
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have iso : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, a, Matrix.vecMul_one]
  have e : ((1+m)/2) • v = -(((1-m)/2) • (V *ᵥ v)) := eq_neg_of_add_eq_zero_left hv
  have f := congrArg (fun x : Component N → ℂ => star x ⬝ᵥ x) e
  simp only [star_neg, star_smul, star_trivial, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, iso, smul_smul] at f
  have p : star v ⬝ᵥ v ≠ 0 := fun q => h0 (dotProduct_star_self_eq_zero.mp q)
  have eq : (((1+m)/2*((1+m)/2) - (1-m)/2*((1-m)/2)) : ℝ) • (star v ⬝ᵥ v) = 0 := by
    rw [sub_smul, f, smul_neg, neg_neg, smul_smul, sub_self]
  have g := (smul_eq_zero.mp eq).resolve_right p
  nlinarith

lemma gaussian_nonneg_factor (D : FieldOp N)
    (form : ∃ V : FieldOp N, star V * V = 1 ∧ V * star V = 1 ∧ D = (1/2:ℝ) • (1 + V))
    (tr : Dᵀ * onSpin chargeConj = onSpin chargeConj * D)
    (conj : onSpin realForm * D.map star = D * onSpin realForm) :
    ∃ r : ℝ, 0 ≤ r ∧ berezin (gaussian (onSpin chargeConj * D)) = (r : ℂ) * massIntegral N := by
  obtain ⟨V,a,b,e⟩ := form
  have affine (m : ℝ) : withMass D m = ((1+m)/2) • 1 + ((1-m)/2) • V := by
    unfold withMass
    rw [e]
    module
  have normal (m : ℝ) : IsStarNormal (withMass D m) := by
    rw [affine]
    constructor
    change star _ * _ = _ * star _
    simp only [star_add, star_smul, star_one, star_trivial, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, a, b]
    module
  have trans (m : ℝ) : (withMass D m)ᵀ * onSpin chargeConj = onSpin chargeConj * withMass D m := by
    unfold withMass
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, tr, one_mul, mul_one]
  have im (m : ℝ) : (pfRatio (withMass D m)).im = 0 := by
    apply pf_real
    have g : ∀ A : FieldOp N, A.map star = (starRingEnd ℂ).mapMatrix A := fun _ => rfl
    have hs : ∀ (r : ℝ) (A : FieldOp N), (starRingEnd ℂ).mapMatrix (r • A) =
        r • (starRingEnd ℂ).mapMatrix A := by
      intro r A
      ext p q
      simp
    unfold withMass
    rw [g, map_add, hs, hs, map_one, ← g, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, conj, one_mul, mul_one]
  have square (m : ℝ) : pfRatio (withMass D m) ^ 2 = det (withMass D m) := by
    unfold pfRatio
    rw [div_pow, pfaffian_sq _ _ _ (normal m) (trans m)]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 charge_ne)
  let f := fun m => (pfRatio (withMass D m)).re
  have cont : Continuous f := by
    apply Complex.continuous_re.comp
    unfold pfRatio withMass
    refine ((pfaffian_continuous _).comp ?_).div_const _
    exact continuous_const.mul ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  have one : f 1 = 1 := by simp [f, pfRatio, withMass, div_self charge_ne]
  have pos : 0 ≤ f 0 := by
    by_contra! hn
    obtain ⟨m,hm,z⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (f 0) (f 1) from ⟨hn, by rw [one]; exact zero_lt_one⟩)
    have root : pfRatio (withMass D m) = 0 := Complex.ext z (im m)
    have ne : det (withMass D m) ≠ 0 := by rw [affine]; exact mass_det_ne V a hm.1
    apply ne
    rw [← square, root]
    simp
  refine ⟨f 0, pos, ?_⟩
  have real : (f 0 : ℂ) = pfRatio (withMass D 0) := Complex.ext rfl (im 0).symm
  have zero : withMass D 0 = D := by simp [withMass]
  have k := gaussian_pfaffian (pairs N) (onSpin chargeConj) (withMass D 0) (normal 0) (trans 0)
  rw [zero] at k
  rw [real, zero, pfRatio, div_mul_eq_mul_div, eq_div_iff charge_ne]
  exact k

end TargetReconstruction
