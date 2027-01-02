import ActualOldNativeRawCompletedHessianRead432
import ActualOldNativeRawFixedPairHessianEntryRadius432
/-! Literal actual completed Hessian has a cardinal-uniform weak radius,
by one fixed pair radius and native normalized pullbacks. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

theorem pairPullbackHessianSub432(x u:I)(A B:PairRole432→PairRole432→ℝ):
    pairPullbackHessian432 x u (A-B)=pairPullbackHessian432 x u A-pairPullbackHessian432 x u B:=by
  ext i j
  unfold pairPullbackHessian432
  simp only [Matrix.sub_apply,Pi.sub_apply,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  split <;> simp_all
theorem pairSumHessianSub432(A B:I→I→FrameOrder→PairRole432→PairRole432→ℝ):
    pairSumHessian432 (A-B)=pairSumHessian432 A-pairSumHessian432 B:=by
  simp [pairSumHessian432,Pi.sub_apply,pairPullbackHessianSub432,Finset.sum_sub_distrib,smul_sub]

theorem pairRestrictNorm432(x u:I)(z:Z):
    ‖pairRestrict432 x u z‖≤‖z‖:=by
  rw [pairRestrictRead432,Prod.norm_def,max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr <;> intro a
  · exact norm_le_pi_norm z (x,a)
  · exact norm_le_pi_norm z (u,a)

theorem actualOldNativeBasedHessianUniformFromPairRadius432
    (r:ℝ)(hr:0<r)
    (hpair:∀A:PairBank432,∀z:PairFrame432,
      ‖A-(fun i j=>(1:Mat2) i j)‖<r→‖z‖<r→
      ∀p q,|pairHessianEntries432 A z p q-pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0 p q|≤1/576)
    (A:F)(z:Z)(hA:‖A-actualOldBasedFlatBank432 (I:=I)‖<r)(hz:‖z‖<r/2):
    ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2:=by
  let P:Matrix (FrameSlot I) (FrameSlot I) ℝ:=frameP
  let G:=fun x u o=>pairHessianEntries432 (A x u o) (pairRestrict432 x u (P*ᵥz))
  let G0:=fun (_ _:I) (_:FrameOrder)=>pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0
  have hPz:‖P*ᵥz‖<r:=by
    have hh:=Matrix.linfty_opNorm_mulVec P z
    have hP:=actualOldNativeFramePNorm432 (I:=I)
    exact hh.trans_lt ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_lt (by linarith))
  have hdiff:∀x u o p q,|(G-G0) x u o p q|≤(1/576:ℝ):=by
    intro x u o p q
    apply hpair
    · have h1:∀x:I,‖(A-actualOldBasedFlatBank432 (I:=I)) x‖<r:=
        (@pi_norm_lt_iff I (fun _=>I→FrameOrder→Fin 2→Fin 2→ℂ) _ (fun _=>inferInstance)
            (A-actualOldBasedFlatBank432 (I:=I)) r hr).mp hA
      have h2:∀u:I,‖(A-actualOldBasedFlatBank432 (I:=I)) x u‖<r:=(pi_norm_lt_iff hr).mp (h1 x)
      have h3:∀o:FrameOrder,‖(A-actualOldBasedFlatBank432 (I:=I)) x u o‖<r:=(pi_norm_lt_iff hr).mp (h2 u)
      exact h3 o
    · exact (pairRestrictNorm432 x u (P*ᵥz)).trans_lt hPz
  have hbudget:=actualOldNativeFrameProjectionBudget432 (G-G0) (1/576:ℝ) (by norm_num) hdiff
  rw [←actualOldBasedFlatJacobianEqH0432,actualOldCompletedHessianRead432,actualOldCompletedHessianRead432,
    actualOldBasedObjectiveHessianRead432,actualOldBasedObjectiveHessianRead432]
  have h0:(fun x u o=>pairHessianEntries432 (actualOldBasedFlatBank432 (I:=I) x u o)
      (pairRestrict432 x u (frameP*ᵥ(0:Z))))=G0:=by
    funext x u o
    rw [Matrix.mulVec_zero,map_zero]
    rfl
  rw [h0]
  change ‖P*((Fintype.card I:ℝ) • pairSumHessian432 G)*P+(1-P)-
      (P*((Fintype.card I:ℝ) • pairSumHessian432 G0)*P+(1-P))‖≤1/2
  rw [show P*((Fintype.card I:ℝ) • pairSumHessian432 G)*P+(1-P)-
      (P*((Fintype.card I:ℝ) • pairSumHessian432 G0)*P+(1-P))=
      P*((Fintype.card I:ℝ) • pairSumHessian432 (G-G0))*P by
      rw [pairSumHessianSub432,smul_sub,Matrix.mul_sub,Matrix.sub_mul]
      abel]
  exact hbudget.trans (by norm_num)

theorem actualOldNativeBasedUniformThreshold432:
    ∃ρ:ℝ,0<ρ ∧ ∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2:=by
  obtain ⟨r,hr,hpair⟩:=pairHessianRadius432 (1/576) (by norm_num)
  refine ⟨r/2,by positivity,?_⟩
  intro I _ _ _ A z hA hz
  exact actualOldNativeBasedHessianUniformFromPairRadius432 r hr hpair A z (hA.trans (by linarith)) hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedUniformThreshold432
