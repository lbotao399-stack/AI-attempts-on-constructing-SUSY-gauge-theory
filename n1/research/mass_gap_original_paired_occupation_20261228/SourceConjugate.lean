import XuGap.PairedFrame

/-!
# Reality on the full source integral
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {N k r : ℕ}

theorem sourceTop_conj {K P : Type*} [Fintype K] [Fintype P] [DecidableEq K]
    [DecidableEq P] (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ) :
    conj (sourceTop e A B) = sourceTop e (barBlock A) (B.map conj) := by
  simp only [sourceTop,map_div₀,berezinTop_conj,sourceWord,linearWord,pairingWord,
    map_prod,pairFactor,map_mul,map_pow,map_ofNat,map_natCast,barBlock,Matrix.map_apply]
  rfl

theorem slotWord_conj (o : I ≃ Fin N) (hn : 0 < N)
    {A J : CBlock I} (hj : barBlock J = J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ J A)
    (B : Matrix (Fin k) I ℂ) :
    conj (slotWord o A B) = slotWord o A ((B.map conj)*J) := by
  have hb := congrArg barBlock (show A * J = J * barBlock A from ha)
  rw [barBlock_mul,barBlock_mul,barBlock_bar,hj] at hb
  have he : Jᵀ * barBlock A * J = A := by
    rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,ho,one_mul]
  have h := slotWord_change o hn (barBlock A) J (B.map conj)
  rw [he,hd,mul_one] at h
  rw [h]
  by_cases hc : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [slotWord_top o hn _ _ hr,slotWord_top o hn _ _ hr,sourceTop_conj]
  rw [slotWord_missing o hn _ _ hc,slotWord_missing o hn _ _ hc,map_zero]

end XuGap

#print axioms XuGap.sourceTop_conj
#print axioms XuGap.slotWord_conj
