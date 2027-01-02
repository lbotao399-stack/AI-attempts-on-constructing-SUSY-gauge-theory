import PatchPaths.Selected

/-! A prescribed lifted sample forces a prescribed coordinate residue in the first box after every choice of the other draws. The native convolution therefore has a uniform pointwise cap. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {L J : ℕ}

theorem residue (t : ActualOldNativeT0BondTag432 L J)
    (d : ActualFirstVariableOffsetChoice L J)
    (hd : actualOldNativeT0BondDecode432 L J d = t) (i : Fin 4) :
    actualFirstVariableResidue L J d i = (actualOldNativeT0Lift432 L J t.val i : ZMod L) := by
  subst t
  rw [actualFirstVariableResidue,actualOldNativeT0BondDecodeMember432,actualOldNativeT0MemberLift432]

variable [NeZero L]

theorem draws (t : ActualOldNativeT0BondTag432 L (J+1)) :
    (Finset.univ.filter (fun d => actualOldNativeT0BondDecode432 L (J+1) d = t)).card ≤
      L^(4*J) := by
  let target := fun i => (actualOldNativeT0Lift432 L (J+1) t.val i : ZMod L)
  rw [← actualFirstVariableResidueCard L J target,← Fintype.card_coe]
  let f : ↥(Finset.univ.filter (fun d => actualOldNativeT0BondDecode432 L (J+1) d = t)) →
      actualFirstVariableResidueFiber L J target :=
    fun d => ⟨d.val,residue t d.val (Finset.mem_filter.mp d.property).2⟩
  exact Fintype.card_le_of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun u : actualFirstVariableResidueFiber L J target =>
      u.val) h))

theorem cap (hJ : 0 < J) (t : ActualOldNativeT0BondTag432 L J) :
    (L:ℝ)^4 * actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t ≤ 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  have count {D B : Type} [Fintype D] [Fintype B] [DecidableEq B] (f : D → B) (v : B) :
      actualOldBoxPushWeight432 f v =
        ((Finset.univ.filter (fun d => f d = v)).card:ℝ) * (Fintype.card D : ℝ)⁻¹ := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    unfold actualOldBoxPushWeight432 actualOldUniformReference432
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : f d = v <;> simp [h]
  rw [count,← mul_assoc,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  have s : Fintype.card (ActualFirstVariableOffsetChoice L (m+1)) =
      L^4 * L^(4*m) := by
    simp only [ActualFirstVariableOffsetChoice,Fintype.card_fun,Fintype.card_fin,pow_mul]
    rw [pow_succ,mul_comm]
  rw [s]
  exact_mod_cast Nat.mul_le_mul_left (L^4) (draws t)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.residue
#print axioms XuGap.JointBox.draws
#print axioms XuGap.JointBox.cap
