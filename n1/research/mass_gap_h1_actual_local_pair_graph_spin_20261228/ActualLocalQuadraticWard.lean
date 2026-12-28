import XuGap.ActualLocalRowFar
import XuGap.ActualShiftCoreAlgebra
import XuGap.ActualOriginalLocalLinearWard
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (Q:Module.End ℂ S.resolution.smooth) (s:Bool)
def actualLocalVariationalOdd (O:Set Momentum) :Set (Module.End ℂ S.resolution.smooth):=
  {A|A∈actualLocalLinearRow X.fields O true∧gradedDiff Q A s∈actualLocalLinearRow X.fields O (true != s)}
def actualLocalQuadraticWard (O:Set Momentum):Submodule ℂ (Module.End ℂ S.resolution.smooth):=
  Submodule.span ℂ ({D|∃ A B,A∈actualLocalVariationalOdd X Q s O∧B∈actualLocalVariationalOdd X Q s O∧D=A*B}∪{1})
def actualLocalQuadratic (O:Set Momentum):Submodule ℂ (Module.End ℂ S.resolution.smooth):=
  Submodule.span ℂ ({D|∃ A B, A∈actualLocalLinearRow X.fields O true∧B∈actualLocalLinearRow X.fields O true∧D=A*B}∪{1})

theorem actualLocalQuadraticWard_mem {O:Set Momentum} {A B:Module.End ℂ S.resolution.smooth}
    (hA:A∈actualLocalVariationalOdd X Q s O) (hB:B∈actualLocalVariationalOdd X Q s O):
    A*B∈actualLocalQuadraticWard X Q s O:=
  Submodule.subset_span (Or.inl ⟨A,B,hA,hB,rfl⟩)
theorem actualLocalQuadraticWard_one {O:Set Momentum}:(1:Module.End ℂ S.resolution.smooth)∈actualLocalQuadraticWard X Q s O:=
  Submodule.subset_span (Or.inr rfl)
theorem actualLocalQuadraticWard_le {O:Set Momentum}:
    actualLocalQuadraticWard X Q s O≤actualLocalQuadratic X O:=by
  apply Submodule.span_mono
  intro D hD
  rcases hD with hD|hD
  · obtain ⟨A,B,hA,hB,rfl⟩:=hD
    exact Or.inl ⟨A,B,hA.1,hB.1,rfl⟩
  · exact Or.inr hD

theorem actualLocalQuadraticWard_remote {O V:Set Momentum} (hO:apart O V)
    {D F:Module.End ℂ S.resolution.smooth}
    (hD:D∈actualLocalQuadraticWard X Q s O) (hF:F∈actualLocalQuadratic X V):
    Commute (oddDiff Q D) F:=by
  induction hD using Submodule.span_induction with
  | mem D hD=>
    rcases hD with hD|hD
    · obtain ⟨A,B,hA,hB,rfl⟩:=hD
      induction hF using Submodule.span_induction with
      | mem F hF=>
        rcases hF with hF|hF
        · obtain ⟨U,V',hU,hV,rfl⟩:=hF
          have h:=actualLocalLinear_centeredWard X.fields hO true s Q A B U V' 0 0
            hA.1 hB.1 hU hV (by simpa using hA.2) (by simpa using hB.2)
          simpa using h
        · change F=1 at hF
          subst F
          exact Commute.one_right _
      | zero=>exact Commute.zero_right _
      | add F G _ _ hF hG=>exact hF.add_right hG
      | smul c F _ hf=>exact hf.smul_right _
    · change D=1 at hD
      subst D
      simp [oddDiff]
  | zero=>simp [oddDiff]
  | add D G _ _ hD hG=>
    rw [show oddDiff Q (D+G)=oddDiff Q D+oddDiff Q G by unfold oddDiff;noncomm_ring]
    exact hD.add_left hG
  | smul c D _ hD=>
    rw [show oddDiff Q (c • D)=c • oddDiff Q D by unfold oddDiff;rw [mul_smul_comm,smul_mul_assoc,smul_sub]]
    exact hD.smul_left _
#print axioms XuGap.actualLocalQuadraticWard_mem
#print axioms XuGap.actualLocalQuadraticWard_one
#print axioms XuGap.actualLocalQuadraticWard_le
#print axioms XuGap.actualLocalQuadraticWard_remote
end XuGap
