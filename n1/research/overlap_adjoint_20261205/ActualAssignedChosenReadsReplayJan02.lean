import ActualOldInheritedChosenBasisProvenance432
import ActualOldOccupiedInheritedGuardedPrior432
import ActualExplicitProvenanceChainFiberJan02

/-! Original selected canonical local provenance depends on only
the numbered first mark/basis reads, not on other coefficients in
each prior exterior polynomial. The original suffix recursion and
all collision/Koszul signs are unchanged. Source candidate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Ext"=>OldInheritedExt432 N.val
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
variable [LinearOrder (SignedSlot (Slot N.val))]

def actualChosenNumberedScalarReadsJan02
    (w:List (Finset Mark→Ext))(cs:List (Finset Mark×Finset Mark))
    (bs:List (Basis×Basis)):List ℂ:=
  List.zipWith (fun F t=>actualOutputCoefficient t.2.1 (F t.1.1)) w (cs.zip bs)

/-- The exact original chosen provenance is equal under equality of
its actual selected scalar read list. Even the malformed/invalid
mark/basis branches have the original zero return. -/
theorem actualChosenProvenanceReplayJan02(odd:Mark→Bool)
    (w w':List (Finset Mark→Ext))(S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (A:Basis)(bs:List (Basis×Basis))
    (hlen:w.length=w'.length)
    (hread:actualChosenNumberedScalarReadsJan02 w cs bs=
      actualChosenNumberedScalarReadsJan02 w' cs bs):
    actualOldInheritedChosenProvenance432 odd w S cs A bs=
      actualOldInheritedChosenProvenance432 odd w' S cs A bs:=by
  classical
  induction w generalizing w' S cs A bs with
  | nil =>
    cases w' with
    | nil=>rfl
    | cons g gs=>simp at hlen
  | cons f fs ih =>
    cases w' with
    | nil=>simp at hlen
    | cons g gs=>
      cases cs with
      | nil=>rfl
      | cons mark ms=>
        cases bs with
        | nil=>rfl
        | cons basis bs=>
          rcases mark with ⟨I,J⟩
          rcases basis with ⟨B,C⟩
          have hr:actualOutputCoefficient B (f I)=actualOutputCoefficient B (g I) ∧
              actualChosenNumberedScalarReadsJan02 fs ms bs=
                actualChosenNumberedScalarReadsJan02 gs ms bs:=by
            simpa [actualChosenNumberedScalarReadsJan02] using hread
          have htail:fs.length=gs.length:=by simpa using hlen
          simp only [actualOldInheritedChosenProvenance432,hr.1]
          rw [ih gs J ms C bs htail hr.2]

/-- The canonical local suffix chains are rebuilt from first sets.
The scalar read list is exactly the aligned role/first-basis/first-
mark list, with no shift from outside suffixes. -/
theorem actualChosenReadFromFirstJan02 {Role:Type}
    (roles:List (Role×Basis×Finset Mark))(f:Role→Finset Mark→Ext):
    actualChosenNumberedScalarReadsJan02 (roles.map (fun t=>f t.1))
      (ActualExplicitProvenanceChainFiberJan02.fromFirst (roles.map (fun t=>t.2.2)))
      (ActualExplicitProvenanceChainFiberJan02.fromFirst (roles.map (fun t=>t.2.1)))=
      roles.map (fun t=>actualOutputCoefficient t.2.1 (f t.1 t.2.2)):=by
  induction roles with
  | nil=>rfl
  | cons t ts ih=>
    simp only [List.map_cons,ActualExplicitProvenanceChainFiberJan02.fromFirst,
      actualChosenNumberedScalarReadsJan02,List.zip_cons_cons,List.zipWith_cons_cons]
    rw [←actualChosenNumberedScalarReadsJan02,ih]


/-- Equality of exactly the one selected coefficient survives the
literal original E raw/principal/companion guard. This does not
assume the entire previous exterior coefficient function is equal. -/
theorem actualChosenGuardedECoeffReplayJan02(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ)(F F':Ext)(B:Basis)
    (h:actualOutputCoefficient B F=actualOutputCoefficient B F'):
    actualOutputCoefficient B (actualOldOccupiedESelected432 v good hard int F)=
      actualOutputCoefficient B (actualOldOccupiedESelected432 v good hard int F'):=by
  classical
  cases v <;>
    simp only [actualOldOccupiedESelected432,actualOldOccupiedERaw432,
      actualOldOccupiedEPrincipal432] <;>
    split <;> simp [map_smul,h] <;> split <;> simp [map_smul,h]

theorem actualChosenGuardedKCoeffReplayJan02(outside:Bool)(hard:ℝ)
    (F F':Ext)(B:Basis)
    (h:actualOutputCoefficient B F=actualOutputCoefficient B F'):
    actualOutputCoefficient B (if outside=true∧hard≠0 then (hard:ℂ) • F else 0)=
      actualOutputCoefficient B (if outside=true∧hard≠0 then (hard:ℂ) • F' else 0):=by
  classical
  split <;> simp [map_smul,h]
end
end Step17Source.Occupied.Marked
