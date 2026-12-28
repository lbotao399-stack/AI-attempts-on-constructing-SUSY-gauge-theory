import XuGap.SkewSaturation

/-!
# Distinct coordinate sources suffice at exact nullity

The nonzero coefficient can be witnessed using an ordered list of
individual field components, all in the original source units.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {k N : ℕ}

theorem slotWord_scale (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (c : Fin k → ℂ) :
    slotWord o A (Matrix.of fun j => c j • B j) =
      (∏ j, c j) * slotWord o A B := by
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    rw [slotWord_top o hn _ _ hr,slotWord_top o hn _ _ hr]
    exact (alternatingSource ((wordSlots hr).trans o.symm) A).toMultilinearMap.map_smul_univ c B
  · simp only [slotWord_missing o hn _ _ h,mul_zero]

theorem slotWord_basis_witness (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (h : slotWord o A B ≠ 0) :
    ∃ s : Fin k → I, Function.Injective s ∧
      slotWord o A (Matrix.of fun j => Pi.single (s j) 1) ≠ 0 := by
  by_cases ht : k ≤ N ∧ (N-k)%2 = 0
  · have hr : k + ((N-k)/2)*2 = N := by omega
    by_contra! he
    let F := alternatingSource ((wordSlots hr).trans o.symm) A
    have hz : F = 0 := by
      apply (Pi.basisFun ℂ I).ext_alternating
      intro s hs
      have hm := he s hs
      rw [slotWord_top o hn _ _ hr] at hm
      simpa only [Pi.basisFun_apply,AlternatingMap.zero_apply] using
        (show F (fun j => Pi.single (s j) 1) = 0 from hm)
    rw [slotWord_top o hn _ _ hr] at h
    apply h
    change F B = 0
    rw [hz,AlternatingMap.zero_apply]
  exact False.elim (h (slotWord_missing o hn A B ht))

theorem slotWord_scaled_witness (o : I ≃ Fin N) (hn : 0 < N) (hi : Even N)
    (A : CBlock I) (ha : Aᵀ = -A) (hk : finrank ℂ (LinearMap.ker A.mulVecLin) = k)
    {a : ℂ} (ha' : a ≠ 0) :
    ∃ s : Fin k → I, Function.Injective s ∧
      slotWord o A (Matrix.of fun j => a • (Pi.single (s j) 1 : I → ℂ)) ≠ 0 := by
  obtain ⟨B,hb⟩ := slotWord_nonzero_at_nullity o hn hi A ha hk
  obtain ⟨s,hs,hm⟩ := slotWord_basis_witness o hn A B hb
  refine ⟨s,hs,?_⟩
  refine ne_of_eq_of_ne (slotWord_scale o hn A (Matrix.of fun j => Pi.single (s j) 1)
    (fun _ => a)) ?_
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => ha') hm

end XuGap

#print axioms XuGap.slotWord_scale
#print axioms XuGap.slotWord_basis_witness
#print axioms XuGap.slotWord_scaled_witness
