import ActualOldNativeRatioUsedParentCard432
import ActualOldNativeRatioUsedEmbedding432
/-! Finite original ratio component literal used endpoint roster.
Each original label lifts uniquely to the actual finite subset of
all its endpoints; every intermediate stored G vertex is untouched.
This is the same ratio product, not a newly selected Gaussian. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
noncomputable section
variable (N:ℕ+)
local instance b1UsedRosterN:NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {I:Type}[DecidableEq I]
variable (F:Finset (RatioLabel (ActualOldOrdinaryNativeCol432 N) I))
local notation "S"=>actualOldNativeRatioUsedEndpoints432 N F
local notation "em"=>(Function.Embedding.mk Subtype.val Subtype.val_injective:Subtype (fun i:I=>i∈actualOldNativeRatioUsedEndpoints432 N F)↪I)

def actualOldNativeRatioUsedFiniteEmbedding432:RatioLabel Col S↪RatioLabel Col I:=⟨actualOldNativeRatioEndpointEmbed432 em,actualOldNativeRatioEndpointEmbedInj432 em⟩

def actualOldNativeRatioUsedFiniteRoster432:Finset (RatioLabel Col S):=by
  classical
  exact F.preimage (actualOldNativeRatioUsedFiniteEmbedding432 N F) (actualOldNativeRatioUsedFiniteEmbedding432 N F).injective.injOn

theorem actualOldNativeRatioUsedFiniteRosterMap432:
    (actualOldNativeRatioUsedFiniteRoster432 N F).map (actualOldNativeRatioUsedFiniteEmbedding432 N F)=F:=by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨l',hl',rfl⟩:=Finset.mem_map.mp hl
    exact Finset.mem_preimage.mp hl'
  · intro hl
    have he:∀i∈ratioEndpoints l,i∈S:=by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr hi⟩
    obtain ⟨l',hl'⟩:=actualOldNativeRatioUsedLabelLift432 S l he
    exact Finset.mem_map.mpr ⟨l',Finset.mem_preimage.mpr (by change actualOldNativeRatioEndpointEmbed432 em l'∈F;rw [hl'];exact hl),hl'⟩

variable [Fintype I]
theorem actualOldNativeRatioUsedFiniteRosterProduct432(A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)
    (j:Col→ℝ)(β:ℂ)(g:ℝ)(loc:I↪Col)(z:I→ℝ):
    (∏l∈actualOldNativeRatioUsedFiniteRoster432 N F,(Complex.exp (ratioExponent A O j β g ((em).trans loc) (z∘em) l)-1))=
    ∏l∈F,(Complex.exp (ratioExponent A O j β g loc z l)-1):=by
  classical
  calc
    _=∏l∈(actualOldNativeRatioUsedFiniteRoster432 N F).map (actualOldNativeRatioUsedFiniteEmbedding432 N F),
      (Complex.exp (ratioExponent A O j β g loc z l)-1):=by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro l _
      rw [(actualOldNativeRatioUsedLabelReadback432 A O j β g loc em z l).1]
      rfl
    _=_:=by rw [actualOldNativeRatioUsedFiniteRosterMap432 N F]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedFiniteRosterMap432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedFiniteRosterProduct432
