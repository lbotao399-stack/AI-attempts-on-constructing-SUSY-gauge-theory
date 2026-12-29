import XuGap.ActualGroundUnitaryFreeEval
import XuGap.ActualGroundCornerCyclic
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

/-- The literal evaluated ground-word free combinations have dense range
at the actual common vacuum, by original compact word cyclicity. -/
theorem actualGroundEval_dense
    (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
    (hGround:S.cut 0 F.vacuum=F.vacuum):
    Dense (↑(LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H))):Set H):=by
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  apply hDense.mono
  intro v hv
  obtain ⟨u,hu,rfl⟩:=hv
  change (u:H)∈LinearMap.range (actualGroundEval (F:=F) (F.vacuum:H))
  induction hu using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨l,rfl⟩:=hx
    obtain ⟨q,hq⟩:=actualGroundAtom_word_surjective F l
    refine ⟨Finsupp.single q 1,?_⟩
    rw [actualGroundEval,Finsupp.linearCombination_single,one_smul,actualGroundAtomColumn_apply,
      hinc,actualGroundAtomAct,hq,actualSectorsWord_vacuum]
  | zero=>simp
  | add a b _ _ ha hb=>exact Submodule.add_mem _ ha hb
  | smul c a _ ha=>exact Submodule.smul_mem _ c ha

#print axioms XuGap.actualGroundEval_dense
end XuGap
