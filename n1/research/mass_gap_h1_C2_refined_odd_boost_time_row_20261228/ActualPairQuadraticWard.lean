import XuGap.ActualLocalQuadraticWard
import XuGap.ActualLocalPairFarSource
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (Q:Module.End ℂ S.resolution.smooth) (s:Bool)
theorem actualVariational_mono {O V:Set Momentum} (h:O⊆V) {A:Module.End ℂ S.resolution.smooth}
    (hA:A∈actualLocalVariationalOdd X Q s O):
    A∈actualLocalVariationalOdd X Q s V:=
  ⟨actualLocalRow_mono X h true hA.1,actualLocalRow_mono X h _ hA.2⟩
theorem actualVariational_shift (hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v))
    {O:Set Momentum} {A:Module.End ℂ S.resolution.smooth}
    (hA:A∈actualLocalVariationalOdd X Q s O) (x:Momentum):
    S.shiftCore x A∈actualLocalVariationalOdd X Q s (translated x O):=by
  refine ⟨actualLocalRow_shift X O true A hA.1 x,?_⟩
  have he:gradedDiff Q (S.shiftCore x A) s=S.shiftCore x (gradedDiff Q A s):=by
    have h:=actualShiftCore_gradedAny S Q A hQ s x
    cases s <;> simpa [gradedDiff,gradedAction,oddDiff] using h
  rw [he]
  exact actualLocalRow_shift X O _ _ hA.2 x

theorem actualQuadraticWard_shift (hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v))
    {O:Set Momentum} {D:Module.End ℂ S.resolution.smooth}
    (hD:D∈actualLocalQuadraticWard X Q s O) (x:Momentum):
    S.shiftCore x D∈actualLocalQuadraticWard X Q s (translated x O):=by
  induction hD using Submodule.span_induction with
  | mem D hD=>
    rcases hD with hD|hD
    · obtain ⟨A,B,hA,hB,rfl⟩:=hD
      rw [actualPairShiftCore_mul]
      exact actualLocalQuadraticWard_mem X Q s (actualVariational_shift X Q s hQ hA x)
        (actualVariational_shift X Q s hQ hB x)
    · change D=1 at hD
      subst D
      have hh:S.shiftCore x (1:Module.End ℂ S.resolution.smooth)=1:=by
        unfold JointSpectrum.shiftCore
        rw [mul_one,←actualPairMoveCore_add,add_neg_cancel,actualPairMoveCore_zero]
      rw [hh]
      exact actualLocalQuadraticWard_one X Q s
  | zero=>simp [JointSpectrum.shiftCore]
  | add A B _ _ hA hB=>rw [actualPairShiftCore_add];exact Submodule.add_mem _ hA hB
  | smul c A _ hA=>unfold JointSpectrum.shiftCore;rw [mul_smul_comm,smul_mul_assoc];exact Submodule.smul_mem _ c hA

theorem actualQuadraticWard_pair {O:Set Momentum} (A B:Module.End ℂ S.resolution.smooth)
    (hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v))
    (hA:A∈actualLocalVariationalOdd X Q s O) (hB:B∈actualLocalVariationalOdd X Q s O) (d:Spatial):
    actualCenteredCore X (actualPairReal (S:=S) A B d)∈
      actualLocalQuadraticWard X Q s (O∪translated (spaceVector d) O)∧
    actualCenteredCore X (actualPairImag (S:=S) A B d)∈
      actualLocalQuadraticWard X Q s (O∪translated (spaceVector d) O):=by
  let V:=O∪translated (spaceVector d) O
  have ha0:=actualVariational_mono X Q s (show O⊆V from subset_union_left) hA
  have hb0:=actualVariational_mono X Q s (show O⊆V from subset_union_left) hB
  have ha:=actualVariational_mono X Q s (show translated (spaceVector d) O⊆V from subset_union_right)
    (actualVariational_shift X Q s hQ hA (spaceVector d))
  have hb:=actualVariational_mono X Q s (show translated (spaceVector d) O⊆V from subset_union_right)
    (actualVariational_shift X Q s hQ hB (spaceVector d))
  let W:=actualLocalQuadraticWard X Q s V
  have hC:actualSpatialPair (S:=S) A B 0 d∈W:=by
    unfold actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact Submodule.add_mem _ (actualLocalQuadraticWard_mem X Q s hb0 ha) (actualLocalQuadraticWard_mem X Q s ha hb0)
  have hC':actualSpatialPairStar (S:=S) A B 0 d∈W:=by
    unfold actualSpatialPairStar actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero]
    exact Submodule.add_mem _ (actualLocalQuadraticWard_mem X Q s hb ha0) (actualLocalQuadraticWard_mem X Q s ha0 hb)
  have h1:(1:Module.End ℂ S.resolution.smooth)∈W:=actualLocalQuadraticWard_one X Q s
  constructor
  · unfold actualCenteredCore actualPairReal
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hC hC')) (Submodule.smul_mem _ _ h1)
  · unfold actualCenteredCore actualPairImag
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hC hC')) (Submodule.smul_mem _ _ h1)

#print axioms XuGap.actualVariational_mono
#print axioms XuGap.actualVariational_shift
#print axioms XuGap.actualQuadraticWard_shift
#print axioms XuGap.actualQuadraticWard_pair
end XuGap
