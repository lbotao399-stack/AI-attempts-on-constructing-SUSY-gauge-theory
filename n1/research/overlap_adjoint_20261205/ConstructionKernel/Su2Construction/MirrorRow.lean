import Su2Construction.TimeData

/-! In the fixed spin basis the last gamma times the charge is a
real signed permutation with both off-diagonal signs. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

theorem gamma_three (i j : Fin 4) : Γ 3 i j =
    if j = i.rev then (if i = 0 ∨ i = 3 then -1 else 1) else 0 := by
  rw [Γ,Symmetry.spin_table]
  have h : ∀ i j : Fin 4, Symmetry.spinTable 3 i j =
      if j = i.rev then (if i = 0 ∨ i = 3 then -1 else 1) else 0 := by decide
  rw [h]
  split_ifs <;> simp

theorem mirror_twice (i : Slot n) : mirrorSlot (mirrorSlot i) = i := by
  simp [mirrorSlot,rsite_rsite]

def mirrorEquiv (n : ℕ) [NeZero n] : Slot n ≃ Slot n :=
  ⟨mirrorSlot,mirrorSlot,mirror_twice,mirror_twice⟩

theorem mirror_entry (i j : Slot n) :
    (-mirT 3 : Op n) i j = if j = mirrorSlot i then mirrorSign i else 0 := by
  rcases i with ⟨x,a,c⟩
  rcases j with ⟨y,b,d⟩
  rw [Matrix.neg_apply,mirT,siteMat_left]
  simp only [liftSpin,rslot,gamma_three,mirrorSign,mirrorSlot,Prod.mk.injEq]
  by_cases hx : rsite 3 x = y
  · subst y
    by_cases hc : c = d
    · subst d
      by_cases h : b = a.rev <;> by_cases h' : a = 0 ∨ a = 3 <;> simp [h,h']
    · simp [hc,Ne.symm hc]
  · simp [hx,Ne.symm hx]

theorem mirror_at (v : Test (Slot n)) (i : Slot n) :
    mirrorRow n v (mirrorSlot i) = star (v i) * mirrorSign i := by
  change ((fun j => star (v j)) ᵥ* (-mirT 3 : Op n)) (mirrorSlot i) = _
  have he : ∀ j, mirrorSlot i = mirrorSlot j ↔ i = j :=
    fun j => (mirrorEquiv n).injective.eq_iff
  simp only [Matrix.vecMul,dotProduct,mirror_entry,he,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem mirror_sign_star (i : Slot n) : star (mirrorSign i) = mirrorSign i := by
  simp only [mirrorSign,star_mul',star_neg,rsgn_star]
  split <;> simp

theorem mirror_square (i : Slot n) : mirrorSign i * mirrorSign i = 1 := by
  unfold mirrorSign
  rw [mul_mul_mul_comm,neg_mul_neg,rsgn_sq,one_mul]
  split <;> simp

theorem sign_fixed (i : Slot n) : mirrorSign (mirrorSlot i) = mirrorSign i := by
  simp only [mirrorSign,mirrorSlot,rsgn_rsite]
  have h : ∀ a : Fin 4, (a.rev = 0 ∨ a.rev = 3) ↔ (a = 0 ∨ a = 3) := by decide
  simp only [h]

theorem mirror_row_sq (v : Test (Slot n)) : mirrorRow n (mirrorRow n v) = v := by
  funext i
  have h := mirror_at (mirrorRow n v) (mirrorSlot i)
  rw [mirror_twice,mirror_at,star_mul',star_star,mirror_sign_star,sign_fixed,
    mul_assoc,mirror_square,mul_one] at h
  exact h

theorem mirror_length (v : Test (Slot n)) : len (mirrorRow n v) = len v := by
  have e : len (mirrorRow n v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq,← Equiv.sum_comp (mirrorEquiv n) (fun i => ‖mirrorRow n v i‖^2)]
    apply Finset.sum_congr rfl
    intro i _
    change ‖mirrorRow n v (mirrorSlot i)‖^2 = _
    rw [mirror_at,norm_mul,norm_star,mul_pow,sq ‖mirrorSign _‖,← norm_mul,
      mirror_square,norm_one,mul_one]
  nlinarith [len_nonneg v,len_nonneg (mirrorRow n v)]

theorem mirror_continuous : Continuous (mirrorRow n) := by
  apply continuous_pi
  intro i
  obtain ⟨j,rfl⟩ := (mirrorEquiv n).surjective i
  change Continuous (fun v => mirrorRow n v (mirrorSlot j))
  simp only [mirror_at]
  exact (continuous_apply j).star.mul continuous_const

theorem rcfg_continuous (d : Fin 4) : Continuous (rcfg (n:=n) d) := by
  apply continuous_pi
  intro l
  unfold rcfg
  by_cases hl : l.2 = d
  · simp only [hl,if_true]; exact (continuous_apply _).inv
  · simp only [hl,if_false]; exact continuous_apply _

end XuGap.Su2Construction
end
