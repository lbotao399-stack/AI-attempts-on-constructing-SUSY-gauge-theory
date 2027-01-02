import TargetBareCloverLiteralLowReference432

/-! The actual central first and second exterior readers on arbitrary
ordered physical bare words, retaining all spatial labels and all
repeated occurrences. Pure scalar/contact terms are zero for these
reads, rather than subtracted from the whole physical word again. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

abbrev PhysicalLetter := Point × Fin 4 × Fin 3

def physicalLetterDelta (i:Fin 4)(a:Fin 3)(q:PhysicalLetter):ℂ:=
  if q=(0,i,a) then 1 else 0

def physicalExteriorWord (w:List PhysicalLetter):Gluinos:=
  (w.map bareGluino).prod

theorem physicalLetterAugment (q:PhysicalLetter): augment (bareGluino q)=0:=by
  rw [augment,bareGluino,ExteriorAlgebra.lift_ι_apply]
  rfl

theorem physicalLetterCut (i:Fin 4)(a:Fin 3)(q:PhysicalLetter)(v:Gluinos):
    cut i a (bareGluino q*v)=physicalLetterDelta i a q • v-bareGluino q*cut i a v:=by
  rw [cut,bareGluino,ExteriorAlgebra.ι,CliffordAlgebra.contractLeft_ι_mul]
  simp [Finsupp.single_apply,physicalLetterDelta,eq_comm]

theorem physicalWordAugment (w:List PhysicalLetter):
    augment (physicalExteriorWord w)=if w=[] then 1 else 0:=by
  cases w with
  | nil=>simp [physicalExteriorWord]
  | cons q w=>simp [physicalExteriorWord,map_mul,physicalLetterAugment]

theorem physicalLetterFirst (i:Fin 4)(a:Fin 3)(q:PhysicalLetter)(v:Gluinos):
    first i a (bareGluino q*v)=physicalLetterDelta i a q*augment v:=by
  simp [first,physicalLetterCut,map_sub,map_smul,smul_eq_mul,map_mul,physicalLetterAugment]

theorem physicalWordFirst (i:Fin 4)(a:Fin 3)(w:List PhysicalLetter):
    first i a (physicalExteriorWord w)=
      match w with
      | [q]=>physicalLetterDelta i a q
      | _=>0:=by
  cases w with
  | nil=>simp [physicalExteriorWord,first_one]
  | cons q w=>
    change first i a (bareGluino q*physicalExteriorWord w)=_
    rw [physicalLetterFirst,physicalWordAugment]
    cases w <;> simp

theorem physicalLetterSecond (i j:Fin 4)(q:PhysicalLetter)(v:Gluinos):
    second i j (bareGluino q*v)=
      physicalLetterDelta i 0 q*first j 0 v-physicalLetterDelta j 0 q*first i 0 v:=by
  rw [second,LinearMap.comp_apply,physicalLetterCut,map_sub,map_smul,smul_eq_mul,physicalLetterFirst]
  rfl

theorem physicalWordSecond (i j:Fin 4)(w:List PhysicalLetter):
    second i j (physicalExteriorWord w)=
      match w with
      | [q,r]=>physicalLetterDelta i 0 q*physicalLetterDelta j 0 r-
        physicalLetterDelta j 0 q*physicalLetterDelta i 0 r
      | _=>0:=by
  cases w with
  | nil=>simp [physicalExteriorWord,second_one]
  | cons q w=>
    change second i j (bareGluino q*physicalExteriorWord w)=_
    rw [physicalLetterSecond,physicalWordFirst,physicalWordFirst]
    cases w with
    | nil=>simp
    | cons r w=>cases w <;> simp

end
end TargetBareClover
#print axioms TargetBareClover.physicalWordFirst
#print axioms TargetBareClover.physicalWordSecond
