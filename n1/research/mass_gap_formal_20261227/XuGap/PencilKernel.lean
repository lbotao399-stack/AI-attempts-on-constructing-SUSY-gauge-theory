import XuGap.ChiralSelection

/-!
# A local pencil detects precisely the invisible zero modes

A projector mark M in D + M(1-D) fixes the marked rows to identity.
At a pencil zero, Mx = 0 and Dx = MDx imply zero real Wilson-circle
form. The Ginsparg-Wilson identity then gives Dx = 0.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem chargedOverlap.grade (h : chargedOverlap D) :
    star D * spinGrade n = spinGrade n * D := by
  have hc := h.charge
  have hh := h.reality.transpose spinReal_unitary spinReal_bar
  rw [chargeForm, mul_neg, neg_mul, neg_inj, ← mul_assoc, hh, mul_assoc, mul_assoc] at hc
  have he := congrArg (fun A => star (spinReal n) * A) hc
  simpa only [← mul_assoc, unitary.star_mul_self_of_mem spinReal_unitary, one_mul] using he

theorem chargedOverlap.circle (h : chargedOverlap D) :
    star D + D = (2 : ℝ) • (star D * D) := by
  have he := congrArg (fun A => spinGrade n * A) h.gw
  change spinGrade n * (D * spinGrade n + spinGrade n * D) =
    spinGrade n * ((2 : ℝ) • (D * spinGrade n * D)) at he
  have hg : spinGrade n * (D * spinGrade n) = star D := by
    rw [← mul_assoc, ← h.grade, mul_assoc, spinGrade_square, mul_one]
  rw [mul_add, hg, ← mul_assoc (spinGrade n) (spinGrade n), spinGrade_square, one_mul,
    Algebra.mul_smul_comm, ← mul_assoc, hg] at he
  exact he

theorem chargedOverlap.energy (h : chargedOverlap D) (x : SpinSpace (FullSlot n)) :
    realForm x D = ‖(toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n)) D x‖ ^ 2 := by
  have hh := congrArg (realForm x) h.circle
  rw [realForm_add, realForm_star, realForm_scale, realForm_square] at hh
  linarith

omit [NeZero n] in
theorem pairDiag_self (m : MajoranaPairs n → ℝ) : star (pairDiag m) = pairDiag m := by
  rw [← barBlock_bar (star (pairDiag m)), barBlock_star_transpose, pairDiag_transpose,
    pairDiag_bar]

theorem chargedOverlap.zero_of_disjoint (h : chargedOverlap D) (m : MajoranaPairs n → ℝ)
    {x : FullSlot n → ℂ} (hm : pairDiag m *ᵥ x = 0)
    (hd : pairDiag m *ᵥ (D *ᵥ x) = D *ᵥ x) : D *ᵥ x = 0 := by
  let e := EuclideanSpace.equiv (FullSlot n) ℂ
  let w := e.symm x
  let T := toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n)
  have h₀ : T (pairDiag m) w = 0 := congrArg e.symm hm
  have h₁ : T (pairDiag m) (T D w) = T D w := congrArg e.symm hd
  have ha := realForm_star_right w (T D w) (pairDiag m)
  rw [pairDiag_self, h₁, h₀, inner_zero_left, Complex.zero_re] at ha
  have hb := h.energy w
  have hw : realForm w D = 0 := ha
  rw [hw, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hb
  exact congrArg e hb

theorem chargedOverlap.pencil_ker (h : chargedOverlap D) {m : MajoranaPairs n → ℝ}
    (hm : m*m = m) (x : FullSlot n → ℂ) :
    pairPencil D m *ᵥ x = 0 ↔ D *ᵥ x = 0 ∧ pairDiag m *ᵥ x = 0 := by
  constructor
  · intro hx
    have hs : pairDiag m * pairPencil D m = pairDiag m := by
      rw [pairPencil, mul_add, ← mul_assoc, ← pairDiag_mul, hm, mul_sub, mul_one]
      abel
    have hz : pairDiag m *ᵥ x = 0 := by
      rw [← hs, ← mulVec_mulVec, hx, mulVec_zero]
    refine ⟨h.zero_of_disjoint m hz ?_,hz⟩
    rw [pairPencil, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, hz,
      zero_sub, ← sub_eq_add_neg, sub_eq_zero] at hx
    exact hx.symm
  · rintro ⟨hx,hz⟩
    rw [pairPencil, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, hx, sub_zero, hz, add_zero]

theorem chargedOverlap.pencil_regular (h : chargedOverlap D) {m : MajoranaPairs n → ℝ}
    (hm : m*m = m) :
    (pairPencil D m).det ≠ 0 ↔
    ∀ x, D *ᵥ x = 0 → pairDiag m *ᵥ x = 0 → x = 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [h.pencil_ker hm]
  constructor
  · intro ha x hx hz
    exact Classical.byContradiction fun he => ha ⟨x,he,hx,hz⟩
  · rintro ha ⟨x,hx,hd,hz⟩
    exact hx (ha _ hd hz)

end XuGap

#print axioms XuGap.chargedOverlap.grade
#print axioms XuGap.chargedOverlap.circle
#print axioms XuGap.chargedOverlap.energy
#print axioms XuGap.pairDiag_self
#print axioms XuGap.chargedOverlap.zero_of_disjoint
#print axioms XuGap.chargedOverlap.pencil_ker
#print axioms XuGap.chargedOverlap.pencil_regular
