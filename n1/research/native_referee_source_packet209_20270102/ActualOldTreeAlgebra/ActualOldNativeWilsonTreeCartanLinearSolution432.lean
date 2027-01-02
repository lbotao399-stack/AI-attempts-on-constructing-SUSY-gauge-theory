import ActualOldNativeWilsonTreeLinearGradient432
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
variable {J Row:Type}[Fintype J][Fintype Row][DecidableEq J]
/-- Original first Wilson normal matrix preserves precisely the native
color fibers when the physical E1 row has the exact color-diagonal
source. This applies to the true active-tree row, not a fitted inverse. -/
theorem actualOldNativeWilsonTreeNormalColor432
    (L:Matrix Row J ℝ)(rc:Row→Fin 3)(jc:J→Fin 3)
    (hColor:∀i j,rc i≠jc j→L i j=0)(j k:J)(h:jc j≠jc k):
    (Lᵀ*L) j k=0:=by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  change L i j*L i k=0
  by_cases hi:rc i=jc j
  · rw [hColor i k (hi.trans_ne h),mul_zero]
  · rw [hColor i j hi,zero_mul]

theorem actualOldNativeWilsonTreeCartanLinearSolution432
    (L:Matrix Row J ℝ)(rc:Row→Fin 3)(jc:J→Fin 3)(b:Row→ℝ)(c:Fin 3)
    (hH:IsUnit (Lᵀ*L).det)
    (hColor:∀i j,rc i≠jc j→L i j=0)
    (hB:∀i,rc i≠c→b i=0):
    ∀j,jc j≠c→actualOldNativeWilsonTreeLinearSolution432 L b j=0:=by
  let H:=Lᵀ*L
  let x:=actualOldNativeWilsonTreeLinearSolution432 L b
  let q:=Lᵀ *ᵥ b
  let w:=fun j:J=>if jc j=c then 0 else x j
  have hQ(j:J)(hj:jc j≠c):q j=0:=by
    change (∑i:Row,L i j*b i)=0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:rc i=c
    · rw [hColor i j (hi.trans_ne hj.symm),zero_mul]
    · rw [hB i hi,mul_zero]
  have hX:H*ᵥx= -q:=by
    dsimp [x,actualOldNativeWilsonTreeLinearSolution432,q,H]
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hH,Matrix.one_mulVec]
  have hW:H*ᵥw=0:=by
    funext j
    by_cases hj:jc j=c
    · change (∑k:J,H j k*w k)=0
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk:jc k=c
      · simp [w,hk]
      · have hh:H j k=0:=actualOldNativeWilsonTreeNormalColor432 L rc jc hColor j k (hj.trans_ne (Ne.symm hk))
        rw [hh,zero_mul]
    · have hsum:(H*ᵥw) j=(H*ᵥx) j:=by
        change (∑k:J,H j k*w k)=∑k:J,H j k*x k
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk:jc k=c
        · have hh:H j k=0:=actualOldNativeWilsonTreeNormalColor432 L rc jc hColor j k (fun h=>hj (h.trans hk))
          rw [hh,zero_mul,zero_mul]
        · simp [w,hk]
      rw [hsum,hX]
      simp [hQ j hj]
  have hw:w=0:=by
    have hh:=congrArg (fun v:J→ℝ=>H⁻¹*ᵥv) hW
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hH,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hh
  intro j hj
  have h:=congrFun hw j
  simpa [w,hj,x] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonTreeNormalColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonTreeCartanLinearSolution432
