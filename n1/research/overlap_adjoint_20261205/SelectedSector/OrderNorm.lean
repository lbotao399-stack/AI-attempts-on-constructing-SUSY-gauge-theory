import SelectedSector.MixedGraph
import SelectedSector.CutSquare

/-! On smooth vectors the two orders of real charges have equal
norm. This follows from the central square, without a mass floor. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

theorem real_commute (u : WeylPair) (j : Fin 4) :
    Commute (Z.fields.susy.P j) (hermitian Z u).act := by
  change Z.fields.susy.P j * _ = _ * Z.fields.susy.P j
  simp only [hermitian,ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,(Z.fields.susy.commQ j 0).eq,(Z.fields.susy.commQ j 1).eq,
    (Z.fields.susy.commBar j 0).eq,(Z.fields.susy.commBar j 1).eq]

theorem central_square (u v : WeylPair) :
    Commute ((hermitian Z u).act * (hermitian Z u).act) (hermitian Z v).act := by
  have hc (i j : Fin 2) : Commute (bispinor Z.fields.susy.P i j) (hermitian Z v).act := by
    change bispinor _ i j * _ = _ * bispinor _ i j
    unfold bispinor
    split_ifs <;> simp only [add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
      (real_commute Z v 0).eq,(real_commute Z v 1).eq,(real_commute Z v 2).eq,
      (real_commute Z v 3).eq]
  rw [core_square,mixed_core]
  apply Commute.symm
  change (hermitian Z v).act * _ = _ * (hermitian Z v).act
  simp only [spinEval,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,(hc 0 0).eq,
    (hc 0 1).eq,(hc 1 0).eq,(hc 1 1).eq]

theorem order_norm (u v : WeylPair) (x : S.resolution.smooth) :
    ‖(hermitian Z u).act ((hermitian Z v).act x)‖ =
    ‖(hermitian Z v).act ((hermitian Z u).act x)‖ := by
  have hc (a b : WeylPair) (y : S.resolution.smooth) :
      (hermitian Z a).act ((hermitian Z a).act ((hermitian Z b).act y)) =
      (hermitian Z b).act ((hermitian Z a).act ((hermitian Z a).act y)) :=
    congrArg (fun M : Module.End ℂ S.resolution.smooth => M y) (central_square Z a b).eq
  have hf (a : WeylPair) (p q : S.resolution.smooth) :
      ⟪(hermitian Z a).act p,q⟫_ℂ = ⟪p,(hermitian Z a).act q⟫_ℂ :=
    (hermitian Z a).formal p q
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),hf u,hc,hf v,
    hf v,hf u,hc,hc]

#print axioms XuGap.SelectedSector.real_commute
#print axioms XuGap.SelectedSector.central_square
#print axioms XuGap.SelectedSector.order_norm
end XuGap.SelectedSector
