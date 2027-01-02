import FieldAdjoint

/-! # Euclidean conjugation and the time plaquette at the reflected site

With the positive word on the left, the matrix is precisely the
Majorana conjugation of Paper.Target times the Wick factors. The
reflected time plaquette has its base translated back one fine link
and is transported to the gluino's site. The renormalization matrix
has a separate, explicit compatibility equation.
-/
namespace Paper.Reflection
open Matrix
noncomputable section
variable {N : ℕ+}

def adjointLabel : Field → Field
  | .bilinear u => .bilinear (!u)
  | .strength i j s => .strength i j (Fin.rev s)

@[simp] theorem adjointLabel_twice (m : Field) : adjointLabel (adjointLabel m) = m := by
  cases m <;> simp [adjointLabel]

def adjointFactor (m : Field) : ℂ :=
  star (timeFactor m) * conjugation m (adjointLabel m) / timeFactor (adjointLabel m)

theorem adjointFactor_wick (m : Field) :
    adjointFactor m * timeFactor (adjointLabel m) =
      star (timeFactor m) * conjugation m (adjointLabel m) := by
  apply div_mul_cancel₀
  cases m with
  | bilinear => exact one_ne_zero
  | strength i j s => simp only [adjointLabel,timeFactor]; split_ifs <;> simp

theorem conjugation_support (m n : Field) (h : n ≠ adjointLabel m) :
    conjugation m n = 0 := by
  cases m with
  | bilinear u =>
    cases n with
    | bilinear v => cases u <;> cases v <;> simp_all [adjointLabel,conjugation]
    | strength => rfl
  | strength i j s =>
    cases n with
    | bilinear => rfl
    | strength r t a =>
      rw [conjugation]
      split_ifs with he
      · rcases he with ⟨rfl,rfl⟩
        fin_cases s <;> fin_cases a <;>
          simp_all [adjointLabel,Fin.rev,chargeConj,gamma,Matrix.mul_apply,Fin.sum_univ_four]
      · rfl

theorem adjointFactor_sum (m : Field) (v : Field → ℂ) :
    ∑ n, star (timeFactor m) * conjugation m n / timeFactor n * v n =
      adjointFactor m * v (adjointLabel m) := by
  rw [Finset.sum_eq_single (adjointLabel m)]
  · rfl
  · intro n _ h
    rw [conjugation_support m n h,mul_zero,zero_div,zero_mul]
  · simp

/-- A time plaquette with the earlier base point, transported one fine link. -/
def earlierStrength (U : GaugeField (N*2)) (x : Lattice N) (i : Fin 4) (a : Fin 3) : ℂ :=
  let y := fineSite x - unitStep 3
  trace (pauli a * ((U (y,3))⁻¹ * plaquette U y i 3 * U (y,3)).val) / (2*Complex.I)

def orientedStrength (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) (a : Fin 3) : ℂ :=
  if i = 3 then (if j = 3 then 0 else -earlierStrength U x j a)
  else if j = 3 then earlierStrength U x i a else fieldStrength U x i j a

def orientedField (x : Lattice N) (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => latticeField x U (.bilinear u)
  | .strength i j s => ∑ a, orientedStrength U x i j a • gluino (x,s,a)

private theorem strength_sign (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    fieldStrength (mirrorFineLinks U) x i j a =
      ((if i = 3 then (-1:ℂ) else 1) * (if j = 3 then (-1:ℂ) else 1)) *
        orientedStrength U (coarseMirror x) i j a := by
  have ht (r : Fin 4) (hr : r ≠ 3) :
      fieldStrength (mirrorFineLinks U) x r 3 a =
        -earlierStrength U (coarseMirror x) r a := by
    simpa only [earlierStrength,fineMirror_step_time,fineSite_coarseMirror] using
      fieldStrength_mirror_time U x hr a
  by_cases hi : i = 3
  · subst i
    by_cases hj : j = 3
    · subst j
      have h := fieldStrength_flip (mirrorFineLinks U) x 3 3 a
      simp only [orientedStrength,if_true,mul_zero]
      linear_combination (1/2:ℂ) * h
    · rw [fieldStrength_flip,ht j hj]
      simp [orientedStrength,hj]
  · by_cases hj : j = 3
    · subst j
      simp [ht i hi,orientedStrength,hi]
    · simp [fieldStrength_mirror_space U x hi hj,orientedStrength,hi,hj]

private theorem factor_strength (i j s : Fin 4) :
    adjointFactor (.strength i j s) =
      ((if i = 3 then (-1:ℂ) else 1) * (if j = 3 then (-1:ℂ) else 1)) *
        (-(chargeConj * gamma 3) (Fin.rev s) s) := by
  have h := adjointFactor_wick (.strength i j s)
  simp only [timeFactor,adjointLabel,conjugation,and_self,if_true] at h
  apply mul_right_cancel₀
    (show ((if i = 3 then -Complex.I else 1) * (if j = 3 then -Complex.I else 1)) ≠ 0 by
      split_ifs <;> simp)
  rw [h]
  split_ifs <;> simp <;> ring

theorem adjoint_letter (hN : Even N.val) (x : Lattice N) (hx : (x 3).val + 1 < N.val/2)
    (U : GaugeField (N*2)) (m : Field) :
    (if fieldParity m then -Complex.I else 1) • reflectedField (opposite N) x U m =
      adjointFactor m • orientedField (coarseMirror x) U (adjointLabel m) := by
  cases m with
  | bilinear u =>
    cases u <;> simp [fieldParity,reflectedField,adjointFactor,orientedField,adjointLabel,
      timeFactor,conjugation]
  | strength i j s =>
    simp only [fieldParity,if_true,reflectedField,opposite_gluino hN x (by omega),
      if_neg hx.ne,mul_one,adjointLabel,orientedField,Finset.smul_sum,smul_smul,
      factor_strength,strength_sign]
    refine Finset.sum_congr rfl fun a _ => ?_
    apply congrArg (· • gluino (coarseMirror x,Fin.rev s,a))
    linear_combination ((if i = 3 then (-1:ℂ) else 1) * (if j = 3 then (-1:ℂ) else 1) *
      orientedStrength U (coarseMirror x) i j a * (chargeConj * gamma 3) (Fin.rev s) s) *
        Complex.I_mul_I

variable (Z : Matrix Field Field ℂ)
variable (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)

include hZ in
theorem adjointMixedField_oriented (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2)) (m : Field) :
    adjointMixedField (opposite N) Z x U m =
      ∑ a, (star (Z m a) * adjointFactor a) •
        orientedField (coarseMirror x) U (adjointLabel a) := by
  rw [adjointMixedField,reflectedMixedField,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : m.fermionic ↔ a.fermionic
  · have he : fieldParity m = fieldParity a := by
      rw [← fieldParity_iff,← fieldParity_iff] at h
      exact Bool.eq_iff_iff.mpr h
    rw [he,smul_comm,adjoint_letter hN x hx U a,smul_smul]
  · rw [hZ m a h,star_zero,zero_smul,smul_zero,zero_mul,zero_smul]

include hZ in
theorem adjointMixedField_intertwine (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2)) (m : Field)
    (he : ∀ a, star (Z m a) * adjointFactor a =
      adjointFactor m * Z (adjointLabel m) (adjointLabel a)) :
    adjointMixedField (opposite N) Z x U m =
      adjointFactor m • ∑ a, Z (adjointLabel m) a • orientedField (coarseMirror x) U a := by
  rw [adjointMixedField_oriented Z hZ hN x hx U m,Finset.smul_sum]
  let e : Field ≃ Field := ⟨adjointLabel,adjointLabel,adjointLabel_twice,adjointLabel_twice⟩
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [he,smul_smul]
  rfl

/- The unshifted tensor uses positive plaquettes also at the reflected
site. This exact difference retains both the field fit and orientation errors. -/
include hZ in
theorem adjointMixedField_difference (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2)) (m : Field) :
    adjointMixedField (opposite N) Z x U m -
      adjointFactor m • mixedField Z (coarseMirror x) U (adjointLabel m) =
    ∑ a, ((star (Z m a) * adjointFactor a) •
      (orientedField (coarseMirror x) U (adjointLabel a) -
        latticeField (coarseMirror x) U (adjointLabel a)) +
      (star (Z m a) * adjointFactor a -
        adjointFactor m * Z (adjointLabel m) (adjointLabel a)) •
          latticeField (coarseMirror x) U (adjointLabel a)) := by
  have he : mixedField Z (coarseMirror x) U (adjointLabel m) =
      ∑ a, Z (adjointLabel m) (adjointLabel a) •
        latticeField (coarseMirror x) U (adjointLabel a) := by
    let e : Field ≃ Field := ⟨adjointLabel,adjointLabel,adjointLabel_twice,adjointLabel_twice⟩
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [adjointMixedField_oriented Z hZ hN x hx U m,he,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_sub,sub_smul,smul_smul]
  abel

def spatialLabel : Field → Prop
  | .bilinear _ => True
  | .strength i j _ => i ≠ 3 ∧ j ≠ 3

theorem orientedField_spatial (x : Lattice N) (U : GaugeField (N*2)) (m : Field)
    (h : spatialLabel m) : orientedField x U (adjointLabel m) =
      latticeField x U (adjointLabel m) := by
  cases m with
  | bilinear => rfl
  | strength i j s =>
    obtain ⟨hi,hj⟩ := h
    simp only [orientedField,adjointLabel,orientedStrength,if_neg hi,if_neg hj,latticeField]

include hZ in
theorem adjointMixedField_spatial (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2)) (m : Field)
    (he : ∀ a, star (Z m a) * adjointFactor a =
      adjointFactor m * Z (adjointLabel m) (adjointLabel a))
    (hs : ∀ a, Z m a ≠ 0 → spatialLabel a) :
    adjointMixedField (opposite N) Z x U m =
      adjointFactor m • mixedField Z (coarseMirror x) U (adjointLabel m) := by
  rw [← sub_eq_zero,adjointMixedField_difference Z hZ hN x hx U m]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← he a,sub_self,zero_smul,add_zero]
  by_cases h : Z m a = 0
  · rw [h,star_zero,zero_mul,zero_smul]
  · rw [orientedField_spatial _ U a (hs a h),sub_self,smul_zero]

theorem position_coarseMirror (a : ℝ) (x : Lattice N) (hx : (x 3).val + 1 < N.val/2) :
    position a (coarseMirror x) =
      WithLp.toLp 2 (fun i : Fin 4 => if i = 3 then -a - position a x 3 else position a x i) := by
  ext i
  change a * (((coarseMirror x i).valMinAbs : ℤ) : ℝ) = _
  by_cases hi : i = 3
  · subst i
    have hv : (coarseMirror x 3).valMinAbs = -1 - (x 3).valMinAbs := by
      rw [ZMod.valMinAbs_def_pos,ZMod.valMinAbs_def_pos,coarseMirror_val]
      split_ifs <;> omega
    change _ = if (3 : Fin 4) = 3 then -a - a * ((x 3).valMinAbs : ℝ) else position a x 3
    rw [if_pos rfl,hv]
    push_cast
    ring
  · simp [position,coarseMirror,hi]

theorem adjointMixedField_one (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val + 1 < N.val/2) (U : GaugeField (N*2)) (m : Field) :
    adjointMixedField (opposite N) 1 x U m =
      adjointFactor m • orientedField (coarseMirror x) U (adjointLabel m) := by
  rw [adjointMixedField]
  have h : reflectedMixedField (opposite N) 1 x U m = reflectedField (opposite N) x U m := by
    simp [reflectedMixedField,Matrix.one_apply,apply_ite star,ite_smul]
  rw [h,adjoint_letter hN x hx U m]

end
end Paper.Reflection
