import XuGap.Sprint04OccupiedRows

/-! Count complex site/spin/adjoint-colour slots before taking any wedge.
The extra detector slots are selected from the minus summand only. -/
noncomputable section
open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace XuGap.Sprint04

abbrev Half (n : ℕ) := (Fin 4 → Fin n) × Fin 2 × Fin 3
abbrev Slot (n : ℕ) := Half n ⊕ Half n

theorem half_card (n : ℕ) : Fintype.card (Half n) = 6 * n ^ 4 := by
  simp [Half, Fintype.card_fun]
  ring

theorem slot_card (n : ℕ) : Fintype.card (Slot n) = 12 * n ^ 4 := by
  rw [Fintype.card_sum, half_card]
  ring

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] (b : OrthonormalBasis ι ℂ E)

theorem basis_ext {A B : Op E} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x
  conv_lhs => rw [← b.sum_repr' x]
  conv_rhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, h]

def mask (s : Finset ι) : Op E :=
  ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (b i)

theorem mask_apply [DecidableEq ι] (s : Finset ι) (i : ι) :
    mask b s (b i) = if i ∈ s then b i else 0 := by
  simp [mask, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply,
    orthonormal_iff_ite.mp b.orthonormal, ite_smul]

theorem mask_idem (s : Finset ι) : mask b s * mask b s = mask b s := by
  classical
  apply basis_ext b
  intro i
  by_cases hi : i ∈ s <;> simp [mul_apply, mask_apply, hi]

theorem tr_mask (s : Finset ι) : tr (mask b s) = s.card := by
  classical
  rw [tr_in_basis b]
  have hi (i : ι) : ⟪b i, mask b s (b i)⟫_ℂ = if i ∈ s then 1 else 0 := by
    rw [mask_apply]
    split <;> simp [orthonormal_iff_ite.mp b.orthonormal]
  simp [hi]

theorem mask_self [CompleteSpace E] (s : Finset ι) : (mask b s)† = mask b s := by
  classical
  apply basis_ext b
  intro i
  apply InnerProductSpace.ext_inner_right_basis b.toBasis
  intro j
  rw [adjoint_inner_left, b.coe_toBasis, mask_apply, mask_apply]
  by_cases h : i = j
  · subst j
    split <;> simp
  · split <;> split <;> simp [b.orthonormal.inner_eq_zero h]

theorem mask_defect [CompleteSpace E] (s : Finset ι) :
    LocalDefect b (mask b s) s.card := by
  classical
  refine ⟨mask b s, mask b s, mask_self b s, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ s
    · exact ⟨1, by simp [mask_apply, h]⟩
    · exact ⟨0, by simp [mask_apply, h]⟩
  · rw [mask_idem, mask_idem]
  · have hop : ‖mask b s‖ ≤ 1 := by
      have h : ‖(mask b s)† * mask b s‖ = ‖mask b s‖ * ‖mask b s‖ :=
        norm_adjoint_comp_self _
      rw [mask_self, mask_idem] at h
      nlinarith
    have hh : hs b (mask b s) = Real.sqrt s.card := by
      simp [hs, mask_apply, apply_ite norm, b.norm_eq_one, ite_pow]
    rw [hh]
    calc
      _ ≤ Real.sqrt s.card * 1 * Real.sqrt s.card := by gcongr
      _ = _ := by rw [mul_one, Real.mul_self_sqrt (by positivity)]

theorem tr_comm (A B : Op E) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

theorem Transition.rank [FiniteDimensional ℂ E] {W F C : Op E}
    (h : Transition W F C) :
    (Module.finrank ℂ (LinearMap.range W.toLinearMap) : ℂ) = tr F := by
  have hw : W * W = W := by
    calc
      _ = W * (C * W) := by rw [h.fixes]
      _ = _ := by rw [← mul_assoc, h.range, h.fixes]
  have hp : LinearMap.IsProj (LinearMap.range W.toLinearMap) W.toLinearMap := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    change (W * W) x = W x
    rw [hw]
  have h₁ := tr_comm W C
  have h₂ := tr_comm F C
  rw [h.range, h.fixes] at h₁
  rw [h.reads, h.factors] at h₂
  exact hp.trace.symm.trans (h₁.symm.trans h₂.symm)

variable {n : ℕ} (u : OrthonormalBasis (Slot n) ℂ E)

def plusSlots (n : ℕ) : Finset (Slot n) :=
  Finset.univ.map (Function.Embedding.inl : Half n ↪ Slot n)

def detector (s : Finset (Half n)) : Finset (Slot n) :=
  s.map (Function.Embedding.inr : Half n ↪ Slot n)

theorem cap_nested (s : Finset (Half n)) :
    mask u (plusSlots n) * (mask u (plusSlots n) + mask u (detector s)) =
      mask u (plusSlots n) := by
  rw [mul_add, mask_idem, add_eq_left]
  apply basis_ext u
  rintro (i | i)
  · simp [mul_apply, mask_apply, detector, Function.Embedding.inr]
  · by_cases hi : i ∈ s <;>
      simp [mul_apply, mask_apply, detector, plusSlots, Function.Embedding.inr,
        Function.Embedding.inl, hi]

theorem occupied_ranks [FiniteDimensional ℂ E] {W C V D : Op E}
    (s : Finset (Half n)) (h8 : s.card = 8)
    (h : Transition W (mask u (plusSlots n)) C)
    (k : Transition V (mask u (plusSlots n) + mask u (detector s)) D) :
    Module.finrank ℂ (LinearMap.range W.toLinearMap) = 6 * n ^ 4 ∧
    Module.finrank ℂ (LinearMap.range V.toLinearMap) = 6 * n ^ 4 + 8 := by
  have h₀ := h.rank
  have h₁ := k.rank
  have hadd (A B : Op E) : tr (A + B) = tr A + tr B :=
    map_add (LinearMap.trace ℂ E) A.toLinearMap B.toLinearMap
  rw [tr_mask, plusSlots, Finset.card_map, Finset.card_univ, half_card] at h₀
  rw [hadd, tr_mask, tr_mask, detector, plusSlots, Finset.card_map, Finset.card_map,
    Finset.card_univ, half_card, h8] at h₁
  constructor
  · exact_mod_cast h₀
  · exact_mod_cast h₁

theorem eight_slot_trace [CompleteSpace E] {W C V D : Op E} {a c d : ℝ}
    (s : Finset (Half n)) (h8 : s.card = 8)
    (h : Transition W (mask u (plusSlots n)) C)
    (k : Transition V (mask u (plusSlots n) + mask u (detector s)) D)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hD : Columns u D a) (hC : Columns u (C†) c)
    (hW : LocalDefect u (V - W) d) :
    TraceBound (D - C) ((1 + a) * d * c + a * 8 * (1 + c)) := by
  apply charged_trace u h k ha hc hD hC hW
  rw [add_sub_cancel_left]
  have he := mask_defect u (detector s)
  rw [detector, Finset.card_map, h8, Nat.cast_ofNat] at he
  exact he

end XuGap.Sprint04

#print axioms XuGap.Sprint04.half_card
#print axioms XuGap.Sprint04.slot_card
#print axioms XuGap.Sprint04.basis_ext
#print axioms XuGap.Sprint04.mask_apply
#print axioms XuGap.Sprint04.mask_idem
#print axioms XuGap.Sprint04.tr_mask
#print axioms XuGap.Sprint04.mask_self
#print axioms XuGap.Sprint04.mask_defect
#print axioms XuGap.Sprint04.tr_comm
#print axioms XuGap.Sprint04.Transition.rank
#print axioms XuGap.Sprint04.cap_nested
#print axioms XuGap.Sprint04.occupied_ranks
#print axioms XuGap.Sprint04.eight_slot_trace
