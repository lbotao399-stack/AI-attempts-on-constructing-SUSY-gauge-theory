import TargetReconstruction.Rotation.Nodes

/-! Finiteness and nonemptiness of the lifts of diagonal sign changes. -/

namespace TargetReconstruction.Rotation.Tail
open Matrix Complex MeasureTheory Paper
noncomputable section

abbrev Lift := (SL2 × SL2) × (Fin 4 → ℝ)
abbrev Signs (s : Fin 4 → ℝ) := ∀ μ, s μ = 1 ∨ s μ = -1

private def axis (i : Fin 4) : Space := EuclideanSpace.single i 1

private lemma time : quaternion (axis 3) = 1 := by
  simp [quaternion, axis, Fin.sum_univ_three, PiLp.single_apply]

private lemma central (A : SL2)
    (h : ∀ y, A.val * quaternion y = quaternion y * A.val) :
    A = 1 ∨ A = -1 := by
  have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (h (axis 0))
  have hy := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (h (axis 2))
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) (h (axis 2))
  simp [axis, quaternion, Fin.sum_univ_three, PiLp.single_apply, pauli, mul_apply,
    Fin.sum_univ_two] at hx hy hz
  have hd : A.val 0 0 = A.val 1 1 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hx
  have hu : A.val 0 1 = 0 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hy / 2
  have hl : A.val 1 0 = 0 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination -hz / 2
  have det := A.property
  rw [det_fin_two, hd, hu, zero_mul, sub_zero, ← sq, sq_eq_one_iff] at det
  rcases det with d | d
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd, hu, hl, d]
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd, hu, hl, d]

private lemma pair {A B C D : SL2} {R : Matrix (Fin 4) (Fin 4) ℝ}
    (h : Turns A B R) (k : Turns C D R) :
    (A = C ∧ B = D) ∨ (A = -C ∧ B = -D) := by
  have e (y : Space) :
      (C⁻¹ * A).val * quaternion y = quaternion y * (B⁻¹ * D).valᵀ := by
    have a := congrArg (fun M => (C⁻¹).val * M * (B⁻¹).valᵀ) ((h y).symm.trans (k y))
    have l : (C⁻¹).val * C.val = 1 := congrArg Subtype.val (inv_mul_cancel C)
    have r : (B⁻¹).val * B.val = 1 := congrArg Subtype.val (inv_mul_cancel B)
    change (C⁻¹).val * (A.val * quaternion y * B.valᵀ) * (B⁻¹).valᵀ =
      (C⁻¹).val * (C.val * quaternion y * D.valᵀ) * (B⁻¹).valᵀ at a
    rw [mul_assoc, mul_assoc (A.val * quaternion y), ← transpose_mul, r, transpose_one,
      mul_one, ← mul_assoc _ _ D.valᵀ, ← mul_assoc _ C.val, l, one_mul] at a
    change (C⁻¹).val * A.val * quaternion y = quaternion y * ((B⁻¹).val * D.val)ᵀ
    simpa only [transpose_mul, mul_assoc] using a
  have t := e (axis 3)
  rw [time, mul_one, one_mul] at t
  rcases central (C⁻¹ * A) (fun y => by rw [e, t]) with a | a
  · rw [a] at t
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = _ at t
    have b : B⁻¹ * D = 1 := by
      apply Subtype.ext
      apply transpose_inj.mp
      simpa using t.symm
    exact .inl ⟨(inv_mul_eq_one.mp a).symm, inv_mul_eq_one.mp b⟩
  · rw [a] at t
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) = _ at t
    have b : B⁻¹ * D = -1 := by
      apply Subtype.ext
      apply transpose_inj.mp
      simpa using t.symm
    exact .inr ⟨by simpa using inv_mul_eq_iff_eq_mul.mp a,
      by simpa using congrArg Neg.neg (inv_mul_eq_iff_eq_mul.mp b).symm⟩

theorem exists_signs : ∃ Γ, IsSigns Γ ∧ Γ.Nonempty := by
  classical
  let E : Set Lift := {q | Signs q.2 ∧ q.1.1.val ∈ unitaryGroup (Fin 2) ℂ ∧
    q.1.2.val ∈ unitaryGroup (Fin 2) ℂ ∧ Turns q.1.1 q.1.2 (diagonal q.2)}
  have hE : E.Finite := by
    apply Set.Finite.of_finite_fibers Prod.snd
    · apply (Set.Finite.pi (fun _ : Fin 4 => (Set.finite_singleton (-1 : ℝ)).insert 1)).subset
      rintro _ ⟨q,hq,rfl⟩ i _
      exact hq.1 i
    · rintro _ ⟨⟨⟨C,D⟩,s⟩,hcd,rfl⟩
      apply ((Set.finite_singleton (((-C,-D),s) : Lift)).insert ((C,D),s)).subset
      rintro ⟨⟨A,B⟩,v⟩ ⟨hab,hv⟩
      change v = s at hv
      subst v
      rcases pair hab.2.2.2 hcd.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  refine ⟨hE.toFinset, fun q => hE.mem_toFinset, ((1,1),fun _ => 1), hE.mem_toFinset.mpr ?_⟩
  refine ⟨fun _ => .inl rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro y
    simp [show diagonal (fun _ : Fin 4 => (1 : ℝ)) = 1 from rfl]

end
end TargetReconstruction.Rotation.Tail
