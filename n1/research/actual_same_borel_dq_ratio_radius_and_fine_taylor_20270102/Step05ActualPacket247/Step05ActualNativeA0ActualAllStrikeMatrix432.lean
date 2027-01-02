import Step05ActualNativeRectangularWeightedAdd432
import Step05ActualNativeA0PhysicalMatrixAction432
import Step05ActualNativeA0AdmittedPhysicalWeighted432
import Step05ActualNativeJointAllCellShell432
import Step05ActualNativeActualEmitterTensorForceReceiver432

/-! Literal original stationary full input on a coarse source B:
fine A0 B, zero original frame, and the same original coarse strike
B. The complete physical joint/strike substitution is the actual A0
periodized matrix with a true identity coarse block, not a fitted
input. Actual before-period A0 bounds transfer without extra volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeInverseShell851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativeJointAllSlot432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M
local notation "Z"=>Link M.val×Fin 3
local instance :DecidableEq Z:=Classical.decEq _

def rawTopNativeActualA0AllStrikeMatrix432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep):
    Matrix S Z ℝ:=
  fun p q=>match p with
    | .inl e=>rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step (.inl e) q
    | .inr (.inl e)=>rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step (.inr e) q
    | .inr (.inr e)=>if e=q then 1 else 0

theorem rawTopNativeActualA0AllStrikeMatrixAction432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))(B:RawTopPhysicalPotential432 M.val):
    rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step *ᵥ(fun q:Z=>B q.1 q.2)=
      rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M)
        (rawTopOriginalNativeStationaryTangent432 N M steps step B) B):=by
  classical
  funext p
  rcases p with p|p
  · exact rawTopNativeA0PhysicalMatrixActionPointwise432 steps step hAbs B (.inl p)
  · rcases p with p|p
    · exact rawTopNativeA0PhysicalMatrixActionPointwise432 steps step hAbs B (.inr p)
    · unfold Matrix.mulVec dotProduct rawTopNativeActualA0AllStrikeMatrix432
      rw [Finset.sum_eq_single p]
      · simp [rawTopNativeJointAllRead432,rawTopNativeOriginalAllStrike432,rawTopNativeJointStrike432]
      · intro q _ hq;simp [Ne.symm hq]
      · simp

theorem rawTopNativeActualA0AllStrikeWeighted432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (ρ K:ℝ)(hK:0≤K)
    (hA:rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step) K):
    rawTopNativeRectCap432 (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step) (K+1):=by
  classical
  let C:=rawTopNativeActualA0AllStrikeMatrix432 (N:=N) (M:=M) steps step
  let a:=rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L
  let b:=rawTopNativeCoarseSourceAnchor432 (M:=M)
  let A:=rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step
  let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
  let E:(Y⊕Z)≃S:=Equiv.sumAssoc (Link N.val×Fin 3) (Site M.val×Fin 3) Z
  have hRead(p:Y)(q:Z):rawTopNativeRectWeight432 a b ρ C (E (.inl p)) q=
      rawTopNativeRectWeight432 a0 b ρ A p q:=by cases p <;>rfl
  have hId(p q:Z):rawTopNativeRectWeight432 a b ρ C (E (.inr p)) q=if p=q then 1 else 0:=by
    by_cases h:p=q
    · subst q
      simp [rawTopNativeRectWeight432,a,b,C,E,rawTopNativeActualA0AllStrikeMatrix432,rawTopNativeJointAllAnchor432,rawTopNativeCoarseSourceAnchor432]
    · simp [rawTopNativeRectWeight432,a,b,C,E,rawTopNativeActualA0AllStrikeMatrix432,rawTopNativeJointAllAnchor432,rawTopNativeCoarseSourceAnchor432,h]
  refine ⟨by linarith,?_,?_⟩
  · intro p
    obtain ⟨y,rfl⟩:=E.surjective p
    rcases y with y|y
    · change (∑q:Z,rawTopNativeRectWeight432 a b ρ C (E (.inl y)) q)≤K+1
      have hh:(∑q:Z,rawTopNativeRectWeight432 a b ρ C (E (.inl y)) q)=
          ∑q:Z,rawTopNativeRectWeight432 a0 b ρ A y q:=Finset.sum_congr rfl (fun q _=>hRead y q)
      rw [hh]
      exact (hA.2.1 y).trans (by linarith)
    · change (∑q:Z,rawTopNativeRectWeight432 a b ρ C (E (.inr y)) q)≤K+1
      have hh:(∑q:Z,rawTopNativeRectWeight432 a b ρ C (E (.inr y)) q)=
          ∑q:Z,if y=q then (1:ℝ) else 0:=Finset.sum_congr rfl (fun q _=>hId y q)
      rw [hh]
      simp
      linarith
  · intro q
    have he:(∑p:Y⊕Z,(match p with
      | .inl y=>rawTopNativeRectWeight432 a0 b ρ A y q
      | .inr z=>(if z=q then 1 else 0)))=∑p:S,rawTopNativeRectWeight432 a b ρ C p q:=by
      apply Fintype.sum_equiv E
      intro p
      cases p with
      | inl y=>exact (hRead y q).symm
      | inr z=>exact (hId z q).symm
    rw [←he,Fintype.sum_sum_type]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact add_le_add (hA.2.2 q) (le_refl (1:ℝ))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0AllStrikeMatrixAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0AllStrikeWeighted432
