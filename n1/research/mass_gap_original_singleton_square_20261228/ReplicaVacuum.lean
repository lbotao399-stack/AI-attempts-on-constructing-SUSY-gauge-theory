import XuGap.RotatedResponse

/-!
# Normalization and single marks in independent replicas
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I] {N k : ℕ}

theorem doubleProbe_vacuum (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    (A E : CBlock I) (ha : Aᵀ = -A) (he : Eᵀ = -E) :
    doubleProbe o (jointForm A E) = slotWord o A (0 : Matrix (Fin 0) I ℂ) *
      slotWord o E (0 : Matrix (Fin 0) I ℂ) := by
  have h := jointWord_decoupled o hn hm A E ha he (0 : Matrix (Fin 0) I ℂ)
  have hz : jointRows (0 : Matrix (Fin 0) I ℂ) 0 = 0 := by ext i; exact Fin.elim0 i
  rw [jointWord,hz,← slotWord_empty o hn hm,mul_comm] at h
  exact h

theorem replicaMinus_det (I : Type*) [Fintype I] [DecidableEq I] (he : Even (Fintype.card I)) :
    (jointForm (-1 : CBlock I) 1).det = 1 := by
  rw [jointForm,det_fromBlocks_zero₂₁,det_neg,det_one,he.neg_one_pow,one_mul,one_mul]

theorem replicaMinus_left (u : I → ℂ) :
    repL u ᵥ* jointForm (-1 : CBlock I) 1 = -repL u := by
  rw [jointForm,vecMul_fromBlocks]
  have hl : repL u ∘ Sum.inl = u := rfl
  have hr : repL u ∘ Sum.inr = 0 := rfl
  rw [hl,hr,vecMul_neg,vecMul_one,vecMul_zero,vecMul_zero,vecMul_one,add_zero,add_zero]
  funext i
  cases i <;> simp [repL]

theorem replicaMinus_right (u : I → ℂ) :
    repR u ᵥ* jointForm (-1 : CBlock I) 1 = repR u := by
  rw [jointForm,vecMul_fromBlocks]
  have hl : repR u ∘ Sum.inl = 0 := rfl
  have hr : repR u ∘ Sum.inr = u := rfl
  rw [hl,hr,vecMul_neg,vecMul_one,vecMul_zero,vecMul_zero,vecMul_one,add_zero,
      zero_add,neg_zero]
  rfl

theorem mixed_mark_zero (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    (A E : CBlock I) (u v : I → ℂ) :
    wedgeStep (repL u) (repR v) (doubleProbe o) (jointForm A E) = 0 := by
  let Y := jointForm (-1 : CBlock I) 1
  have he : Even (Fintype.card I) := by
    rw [Fintype.card_congr o,Fintype.card_fin,← hm]
    exact ⟨m,by omega⟩
  have h (M : CBlock (I ⊕ I)) : doubleProbe o M = doubleProbe o (Yᵀ * M * Y) := by
    rw [doubleProbe_change o hn,show Y.det = 1 from replicaMinus_det I he,mul_one]
  have hy : Yᵀ * jointForm A E * Y = jointForm A E := by
    simp [Y,jointForm,fromBlocks_transpose,fromBlocks_multiply]
  have hp := pull_step h (jointForm A E) (repL u) (repR v)
  have hl : exteriorResponse (doubleProbe o) := slotResponse (jointOrder o) (by omega) _
  obtain ⟨L,hL⟩ := hl (jointForm A E)
  have hs : exteriorPair (-repL u) (repR v) = -exteriorPair (repL u) (repR v) := by
    ext
    simp [exteriorPair,vecMulVec_apply]
    ring
  rw [hy,show repL u ᵥ* Y = _ from replicaMinus_left u,
    show repR v ᵥ* Y = _ from replicaMinus_right v,hL,hL,hs,map_neg] at hp
  rw [hL]
  exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp hp))).resolve_left
    (by norm_num : (2:ℂ) ≠ 0)

end XuGap

#print axioms XuGap.doubleProbe_vacuum
#print axioms XuGap.replicaMinus_det
#print axioms XuGap.replicaMinus_left
#print axioms XuGap.replicaMinus_right
#print axioms XuGap.mixed_mark_zero
