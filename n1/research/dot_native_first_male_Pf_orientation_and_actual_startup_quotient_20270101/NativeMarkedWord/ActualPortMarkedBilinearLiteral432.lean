import ActualPortMarkedLocalBilinear432

/-! Expanding the actual one-site matrix form yields exactly the
literal ordered spin-color bilinear sum, with no extra 1/2. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortMarkedBilinearLiteral432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (x:Site N)(C:Op SpinIdx)(K:Op (Fin 3)):
    actualPortMarkedBilinearLight432 N x C K=
      (∑ s:SpinIdx,∑ t:SpinIdx,∑ a:Fin 3,∑ b:Fin 3,
       (C s t*K a b) • (actualPortGrassGen432 (x,s,a)*actualPortGrassGen432 (x,t,b))) -
      6 • 1 := by
  unfold actualPortMarkedBilinearLight432 actualPortGrassForm432
  rw [smul_smul,show (2:ℂ)*(1/2:ℂ)=1 by norm_num,one_smul]
  congr 1
  simp only [Fintype.sum_prod_type]
  unfold actualPortLocalBilinearBlock432
  -- All terms outside the marked site vanish.
  simp only [jump_apply,Equiv.refl_apply]
  have hread : ∀ y z:Site N,∀ s a t b,
    (if y=z then (if y=x then C ⊗ₖ K else 0 : Op (SpinIdx×Fin 3)) (s,a) (t,b) else 0) =
      if y=x ∧ z=x then C s t*K a b else 0 := by
    intro y z s a t b
    by_cases hy:y=x
    · subst y
      by_cases hz:z=x
      · subst z; simp [Matrix.kronecker_apply]
      · simp [hz,Ne.symm hz]
    · by_cases hz:y=z
      · subst z; simp [hy]
      · simp [hy,hz]
  simp_rw [hread]
  simp only [ite_smul,zero_smul,ite_and]
  -- Sum first over the two site indices, then permute the spins/colors.
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro s hs
  exact Finset.sum_comm
end
end Paper
#print axioms Paper.actualPortMarkedBilinearLiteral432
