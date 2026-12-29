import XuGap.ActualOriginalCatalogueWordDense
import XuGap.ActualOriginalCombinedVectorRoster
noncomputable section
open Set
namespace XuGap.NativeSchwartz
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable J] [Nonempty J]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (b:J→ι)
 (f:ℕ→SpaceTest) (hf:∀ n,HasCompactSupport (⇑(f n):Momentum→ℂ))
def actualOriginalCatalogueAtomDecode (n:ℕ):J×ℕ:=
  (Encodable.decode n).getD (Classical.choice inferInstance,0)
def actualOriginalCatalogueAtomAt (n:ℕ):F.fields univ:=
  actualOriginalCatalogueAtom F b f hf (actualOriginalCatalogueAtomDecode (J:=J) n)
def actualOriginalCataloguePrefixList (l:List ℕ):List (J×ℕ):=
  l.map (actualOriginalCatalogueAtomDecode (J:=J))
def actualOriginalCatalogueListCode (l:List ℕ):ℕ:=
  Encodable.encode (actualOriginalCataloguePrefixList (J:=J) l)
def actualOriginalCatalogueWordCodes (n:ℕ):List ℕ:=
  (actualOriginalCatalogueWordEnum (J:=J) n).map Encodable.encode
theorem actualOriginalCataloguePrefixList_encode (l:List (J×ℕ)):
    actualOriginalCataloguePrefixList (J:=J) (l.map Encodable.encode)=l:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [actualOriginalCataloguePrefixList,actualOriginalCatalogueAtomDecode,Encodable.encodek,
      show List.map (actualOriginalCatalogueAtomDecode (J:=J)) (List.map Encodable.encode l)=l from ih]
variable (odd:ℕ→H) (B:ℕ→H→L[ℂ]H)
local notation "w" => actualCombinedSourceRoster (F.vacuum:H) (actualOriginalCatalogueWordRoster F b f hf) odd B
def actualOriginalCombinedPrefixIndex (l:List ℕ):ℕ:=
  actualCombinedExprIndex (.word (actualOriginalCatalogueListCode (J:=J) l))
theorem actualOriginalCombinedPrefix_read (l:List ℕ):
    w (actualOriginalCombinedPrefixIndex (J:=J) l)=(F.word (l.map (actualOriginalCatalogueAtomAt F b f hf)):H):=by
  rw [actualOriginalCombinedPrefixIndex,actualCombinedSourceRoster_expr]
  change actualOriginalCatalogueWordRoster F b f hf (actualOriginalCatalogueListCode (J:=J) l)=_
  rw [actualOriginalCatalogueListCode,actualOriginalCatalogueWordRoster_encode]
  congr 1
  simp [actualOriginalCatalogueWord,actualOriginalCataloguePrefixList,actualOriginalCatalogueAtomAt,List.map_map]
  rfl
theorem actualOriginalCombinedPrefix_empty:w (actualOriginalCombinedPrefixIndex (J:=J) [])=F.vacuum:=by
  rw [actualOriginalCombinedPrefix_read F b f hf odd B]
  rfl
theorem actualOriginalCombinedPrefix_step (n:ℕ) (l:List ℕ):
    ((actualOriginalCatalogueAtomAt F b f hf n).val.act
      ⟨w (actualOriginalCombinedPrefixIndex (J:=J) l),by
        rw [actualOriginalCombinedPrefix_read F b f hf odd B];exact (F.word _).property⟩:H)=
       w (actualOriginalCombinedPrefixIndex (J:=J) (n::l)):=by
  have he:(⟨w (actualOriginalCombinedPrefixIndex (J:=J) l),by
        rw [actualOriginalCombinedPrefix_read F b f hf odd B];exact (F.word _).property⟩:S.resolution.smooth)=
        F.word (l.map (actualOriginalCatalogueAtomAt F b f hf)):=Subtype.ext (actualOriginalCombinedPrefix_read F b f hf odd B l)
  rw [he,actualOriginalCombinedPrefix_read F b f hf odd B (n::l)]
  rfl
theorem actualOriginalCombinedWordCode_read (n:ℕ):
    w (actualCombinedExprIndex (.word n))=
      w (actualOriginalCombinedPrefixIndex (J:=J) (actualOriginalCatalogueWordCodes (J:=J) n)):=by
  rw [actualCombinedSourceRoster_expr,actualOriginalCombinedPrefixIndex,actualCombinedSourceRoster_expr]
  change actualOriginalCatalogueWordRoster F b f hf n=actualOriginalCatalogueWordRoster F b f hf _
  unfold actualOriginalCatalogueListCode actualOriginalCatalogueWordCodes
  rw [actualOriginalCataloguePrefixList_encode,actualOriginalCatalogueWordRoster_encode]
  rfl
#print axioms actualOriginalCataloguePrefixList_encode
#print axioms actualOriginalCombinedPrefix_read
#print axioms actualOriginalCombinedPrefix_empty
#print axioms actualOriginalCombinedPrefix_step
#print axioms actualOriginalCombinedWordCode_read
end XuGap.NativeSchwartz
