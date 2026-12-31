import OriginalActualCanonicalOpenWord851
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.List.Pairwise

/-! Actual exterior output coefficient extraction. Canonical sorted
words are the true Mathlib exterior basis on the signed output
coordinate space, not an arbitrary assigned coordinate functional.
The zero/collision/signed canonical word yields the actual coefficient
read by a fixed target exterior basis monomial. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
noncomputable section
variable {O:Type*}[LinearOrder O]
local notation "V" => (O→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V

def actualOutputBasis : Module.Basis (Finset O) ℂ Ext :=
  (Finsupp.basisSingleOne (R:=ℂ) (ι:=O)).ExteriorAlgebra

def actualOutputCoefficient (target:Finset O):Ext→ₗ[ℂ] ℂ:=
  (actualOutputBasis (O:=O)).coord target

theorem actualOpenProductList (w:List O):
    openProduct (signedBasis O) w =
      (w.map (fun i=>ExteriorAlgebra.ι ℂ (signedBasis O i))).prod:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>simp only [openProduct,List.map_cons,List.prod_cons,ih]

theorem actualSortedOpenBasis (w:List O)(hw:w.Pairwise (·<·)):
    actualOutputBasis (O:=O) w.toFinset=openProduct (signedBasis O) w:=by
  classical
  let f : Fin w.length ↪o O:=OrderEmbedding.ofStrictMono w.get (fun _ _ h=>hw.rel_get_of_lt h)
  let s:=Set.powersetCard.ofFinEmbEquiv f
  have hs:s.val=w.toFinset:=by
    ext i
    change i∈s ↔ i∈w.toFinset
    rw [show s=Set.powersetCard.ofFinEmbEquiv f by rfl,Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
      List.mem_toFinset]
    change (∃j:Fin w.length,f j=i)↔i∈w
    exact List.mem_iff_get.symm
  rw [←hs]
  unfold actualOutputBasis
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  change ExteriorAlgebra.ιMulti ℂ w.length
    ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) ∘ (Set.powersetCard.ofFinEmbEquiv.symm s))=_
  rw [show Set.powersetCard.ofFinEmbEquiv.symm s=f by exact Set.powersetCard.ofFinEmbEquiv.symm_apply_apply f]
  rw [ExteriorAlgebra.ιMulti_apply,actualOpenProductList]
  have hl:List.ofFn (fun i:Fin w.length=>w.get i)=w:=List.ofFn_getElem
  have hm:List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ (signedBasis O (w.get i)))=
      w.map (fun i=>ExteriorAlgebra.ι ℂ (signedBasis O i)):=by
    change List.ofFn ((fun i=>ExteriorAlgebra.ι ℂ (signedBasis O i)) ∘ w.get)=_
    rw [←List.map_ofFn,hl]
  change (List.ofFn (fun i:Fin w.length=>ExteriorAlgebra.ι ℂ ((Finsupp.basisSingleOne (R:=ℂ) (ι:=O)) (w.get i)))).prod=_
  simpa only [Finsupp.coe_basisSingleOne,signedBasis] using congrArg List.prod hm

theorem actualCanonicalCoefficient (word:List O)(target:Finset O):
    actualOutputCoefficient target (openProduct (signedBasis O) word)=
      match actualCanonicalOpen word with
      | none=>0
      | some (z,w)=>if w.toFinset=target then z else 0:=by
  classical
  rw [←actualCanonicalOpenExact (signedBasis O) word]
  cases h:actualCanonicalOpen word with
  | none=>simp [evalOpen]
  | some q=>
    rcases q with ⟨z,w⟩
    have hs: w.Pairwise (·<·):=(actualCanonicalOpenData word z w h).2.2
    rw [evalOpen,←actualSortedOpenBasis w hs,map_smul]
    by_cases he:w.toFinset=target
    · simp [actualOutputCoefficient,he]
    · simp [actualOutputCoefficient,he,Ne.symm he]

end
end XuGap.ActualExteriorCoefficientRead851
#print axioms XuGap.ActualExteriorCoefficientRead851.actualOpenProductList
#print axioms XuGap.ActualExteriorCoefficientRead851.actualSortedOpenBasis
#print axioms XuGap.ActualExteriorCoefficientRead851.actualCanonicalCoefficient
