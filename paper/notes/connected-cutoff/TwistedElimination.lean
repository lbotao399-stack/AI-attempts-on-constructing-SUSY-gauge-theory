import PairGenerating

/-! # Schur elimination for the paired chiral source

The congruence uses ordinary transpose. The first member of each ordered
charge pair receives the whole factor 1-r. This fixes the phase of the
determinant of the change of variables without a choice of square root.
-/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open Matrix ConnectedCutoff
noncomputable section

/-- A purely algebraic congruence. No invertibility of D, C or the Schur
complement is required. -/
theorem twist_schur {n : Type} [Fintype n] [DecidableEq n]
    (C D R L : Matrix n n ℂ) (hC : Cᵀ = -C)
    (hL : Lᵀ * C * L = C * (1 - R))
    (hS : L * L⁻¹ = 1) (hR : (1 - R) * (1 - R)⁻¹ = 1) :
    (fromBlocks L⁻¹ (1 - R)⁻¹ 0 (1 : Matrix n n ℂ))ᵀ *
        fromBlocks (C * (R - 1)) C C (C * (D - 1)) *
        fromBlocks L⁻¹ (1 - R)⁻¹ 0 (1 : Matrix n n ℂ) =
      fromBlocks (-C) 0 0 (C * (D + R * (1 - R)⁻¹)) := by
  let H := (1 - R)⁻¹
  let S := L⁻¹
  let A := C * (R - 1)
  change L * S = 1 at hS
  change (1 - R) * H = 1 at hR
  change (fromBlocks S H 0 (1 : Matrix n n ℂ))ᵀ *
      fromBlocks A C C (C * (D - 1)) * fromBlocks S H 0 (1 : Matrix n n ℂ) =
    fromBlocks (-C) 0 0 (C * (D + R * H))
  have hA : A = -(Lᵀ * C * L) := by
    unfold A
    rw [hL, ← mul_neg, neg_sub]
  have hAT : Aᵀ = -A := by
    rw [hA, transpose_neg, transpose_mul, transpose_mul, transpose_transpose, hC]
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have hAH : A * H = -C := by
    rw [hA, hL, neg_mul, mul_assoc, hR, mul_one]
  have hHA : Hᵀ * A = -C := by
    have ht := congrArg Matrix.transpose hAH
    rw [transpose_mul, hAT, mul_neg, transpose_neg, hC, neg_neg] at ht
    rw [← ht, neg_neg]
  have hSA : Sᵀ * (A * S) = -C := by
    have hST : Sᵀ * Lᵀ = 1 := by rw [← transpose_mul, hS, transpose_one]
    rw [hA, neg_mul, mul_neg, mul_assoc (Lᵀ * C) L S, hS, mul_one, ← mul_assoc, hST, one_mul]
  have h22 : C * H + C * (D - 1) = C * (D + R * H) := by
    rw [sub_mul, one_mul] at hR
    have hH := sub_eq_iff_eq_add.mp hR
    rw [← mul_add]
    congr 1
    calc
      H + (D - 1) = (1 + R * H) + (D - 1) := by rw [← hH]
      _ = D + R * H := by noncomm_ring
  rw [mul_assoc, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, mul_zero, add_zero, mul_one,
    hAH, neg_add_cancel, h22]
  rw [fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, hSA, ← mul_assoc Hᵀ A S,
    hHA, neg_mul, neg_add_cancel]

variable {N : ℕ+}

/-- The two chiral values, in the spin ordering of Paper.pairs. -/
def twistElimEntry (z : ℂ) (p : Component N) : ℂ :=
  if p.2.1.val < 2 then z else star z

def twistElimR (N : ℕ+) (z : ℂ) : FieldOp N := diagonal (twistElimEntry z)

def twistElimL (N : ℕ+) (z : ℂ) : FieldOp N :=
  diagonal fun i => if ((pairs N).symm i).2 then 1 else 1 - twistElimEntry z i

def twistElimT (N : ℕ+) (z : ℂ) : FieldOp N :=
  diagonal fun i => twistElimEntry z i / (1 - twistElimEntry z i)

def twistElimQ (N : ℕ+) (z : ℂ) :
    Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  fromBlocks (twistElimL N z)⁻¹ (1 - twistElimR N z)⁻¹ 0 (1 : FieldOp N)

theorem twistElimEntry_pairs (z : ℂ) (p : Lattice N × Fin 3 × Bool) (b : Bool) :
    twistElimEntry z (pairs N (p,b)) = if p.2.2 then z else star z := by
  rcases p with ⟨x,a,c⟩
  cases c <;> cases b <;> rfl

/-- Conversion to the diagonal appearing in pairGenerating_kernel. -/
theorem twistElimR_pairs (N : ℕ+) (z : ℂ) :
    twistElimR N z =
      diagonal (fun i => if ((pairs N).symm i).1.2.2 then z else star z) := by
  unfold twistElimR
  apply congrArg diagonal
  funext i
  obtain ⟨⟨p,b⟩,rfl⟩ := (pairs N).surjective i
  rw [Equiv.symm_apply_apply, twistElimEntry_pairs]

theorem twistElimR_sub (N : ℕ+) (z : ℂ) :
    1 - twistElimR N z =
      diagonal (fun i : Component N => 1 - twistElimEntry z i) := by
  rw [twistElimR, ← diagonal_sub (fun _ : Component N => (1 : ℂ)) (twistElimEntry z),
    diagonal_one]

theorem twistElimT_ratio (N : ℕ+) (z : ℂ) :
    twistElimT N z = twistElimR N (z / (1 - z)) := by
  unfold twistElimT twistElimR
  apply congrArg diagonal
  funext p
  unfold twistElimEntry
  by_cases h : p.2.1.val < 2
  · simp only [if_pos h]
  · simp only [if_neg h, star_div₀, star_sub, star_one]

theorem twistElimL_charge (N : ℕ+) (z : ℂ) :
    (twistElimL N z)ᵀ * onSpin chargeConj * twistElimL N z =
      onSpin chargeConj * (1 - twistElimR N z) := by
  rw [twistElimR_sub, charge_pairing]
  ext x y
  obtain ⟨⟨p,b⟩,rfl⟩ := (pairs N).surjective x
  obtain ⟨⟨q,c⟩,rfl⟩ := (pairs N).surjective y
  by_cases h : p = q
  · subst q
    cases b <;> cases c <;> simp [twistElimL, pairing_apply, twistElimEntry_pairs]
  · simp [twistElimL, pairing_apply, h]

theorem twistElimL_det (N : ℕ+) (z : ℂ) :
    (twistElimL N z).det = (‖1 - z‖ : ℂ) ^ (6*N.val^4) := by
  have hprod : (1 - z) * (1 - star z) = (‖1 - z‖ : ℂ)^2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
    change (1 - z) * (1 - star z) = (1 - z) * star (1 - z)
    rw [star_sub, star_one]
  have hc : Fintype.card (Lattice N) = N.val^4 := by
    simp only [Lattice, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [twistElimL, det_diagonal, ← (pairs N).prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte,
    one_mul, twistElimEntry_pairs]
  simp_rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ _x : Lattice N, ∏ _a : Fin 3, (1 - z) * (1 - star z)) = _
  simp only [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, ← pow_mul]

theorem twistElimQ_det (N : ℕ+) (z : ℂ) :
    (twistElimQ N z).det = ((‖1 - z‖ : ℂ) ^ (6*N.val^4))⁻¹ := by
  rw [twistElimQ, det_fromBlocks_zero₂₁, det_one, mul_one, det_nonsing_inv,
    Ring.inverse_eq_inv, twistElimL_det]

theorem twistElimR_inverse (N : ℕ+) (z : ℂ) (hz : z ≠ 1) :
    (1 - twistElimR N z) * (1 - twistElimR N z)⁻¹ = 1 ∧
    twistElimR N z * (1 - twistElimR N z)⁻¹ = twistElimT N z := by
  have hne (i : Component N) : 1 - twistElimEntry z i ≠ 0 := by
    unfold twistElimEntry
    split
    · exact sub_ne_zero.mpr (Ne.symm hz)
    · rw [← star_one ℂ, ← star_sub]
      exact star_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hz))
  let H := diagonal (fun i : Component N => (1 - twistElimEntry z i)⁻¹)
  have hH : (1 - twistElimR N z) * H = 1 := by
    unfold H
    rw [twistElimR_sub, diagonal_mul_diagonal]
    simp only [fun i => mul_inv_cancel₀ (hne i), diagonal_one]
  rw [Matrix.inv_eq_right_inv hH]
  refine ⟨hH, ?_⟩
  unfold H twistElimR twistElimT
  rw [diagonal_mul_diagonal]
  simp only [div_eq_mul_inv]

/-- The exact doubled kernel. Specialize D to overlap cut U and use
twistElimR_pairs to match the paired source in pairGenerating_kernel. -/
theorem twistElim_congr (D : FieldOp N) (z : ℂ) (hz : z ≠ 1) :
    (twistElimQ N z)ᵀ *
        fromBlocks (onSpin chargeConj * (twistElimR N z - 1))
          (onSpin chargeConj) (onSpin chargeConj) (onSpin chargeConj * (D - 1)) *
        twistElimQ N z =
      fromBlocks (-onSpin chargeConj) 0 0 (onSpin chargeConj * (D + twistElimT N z)) := by
  have hL : (twistElimL N z).det ≠ 0 := by
    rw [twistElimL_det]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))))
  obtain ⟨hR, hT⟩ := twistElimR_inverse N z hz
  rw [← hT]
  exact twist_schur (onSpin chargeConj) D (twistElimR N z) (twistElimL N z)
    charge_transpose (twistElimL_charge N z)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL)) hR

theorem twistElim_source (cut : Lattice N) (U : GaugeField N) (z : ℂ) (hz : z ≠ 1) :
    (twistElimQ N z)ᵀ *
        fromBlocks (onSpin chargeConj *
          (diagonal (fun i => if ((pairs N).symm i).1.2.2 then z else star z) - 1))
          (onSpin chargeConj) (onSpin chargeConj) (onSpin chargeConj * (overlap cut U - 1)) *
        twistElimQ N z =
      fromBlocks (-onSpin chargeConj) 0 0
        (onSpin chargeConj * (overlap cut U + twistElimR N (z / (1 - z)))) := by
  simpa only [twistElimT_ratio, twistElimR_pairs] using twistElim_congr (overlap cut U) z hz

end
end Paper.Occupied
