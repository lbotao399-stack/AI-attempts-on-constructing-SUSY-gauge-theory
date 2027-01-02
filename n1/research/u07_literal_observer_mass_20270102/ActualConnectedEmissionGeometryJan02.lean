import ActualChronologicalConnectedFullBank432
import ActualIntrinsicEmittedGeometryJan02

/- Actual original connected and restored emission metadata.
   No new support or anchor is inferred from numerical evaluation.
   Source candidate: original complete selection receipts remain. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
noncomputable section
variable {Site Label ExtLabel Out:Type*} [DecidableEq Site]
  [Fintype Label][DecidableEq Label][Fintype ExtLabel][LinearOrder ExtLabel]
  [Fintype Out][LinearOrder Out]
variable (Γ:Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out))

/-- Every actual Epre cluster stores its original complete rooted
support and original anchor, and no assigned flag. -/
def actualConnectedRegularGeometryJan02{H:ℕ}
    (a:ActualFullRegularTuple Γ H)(o:Site)
    (_h:o∈actualFullRegularRootedSupport Γ a)
    (tag:Label):ActualIntrinsicRegularEmissionJan02 Site Label:=
  ⟨tag,actualFullRegularRootedSupport Γ a,o⟩

variable (F:Finset Label)

def actualRestoredOwnerSupportJan02{H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):Finset Site:=
  (actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).biUnion (fun l=>(Γ l).X) ∪
    (Finset.univ.filter (fun a:actualFullOmittedRegular Γ F (H:=H)=>0<mult a)).biUnion
      (fun a=>actualFullRegularRootedSupport Γ a.1)

def actualRestoredOwnerFlagsJan02:Finset Site:=
  (actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).biUnion (fun l=>(Γ l).D)

theorem actualRestoredOwnerFlagsSubsetJan02{H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (hΓ:∀l,(Γ l).D⊆(Γ l).X):
    actualRestoredOwnerFlagsJan02 Γ F⊆actualRestoredOwnerSupportJan02 Γ F mult:=by
  intro x hx
  obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,hl,hΓ l hx⟩)

/-- A genuine restored owner has at least one original selected
flagged leaf. Its root may be that leaf's actual chosen anchor;
the original complete connected owner enumeration supplies the
actual anchor and full support membership. Do not replace K by
initial selected leaves. -/
def actualConnectedFlaggedGeometryJan02{H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (o:Site)(_ho:o∈actualRestoredOwnerSupportJan02 Γ F mult)
    (_hD:(actualRestoredOwnerFlagsJan02 Γ F).Nonempty)
    (tag:Label):ActualIntrinsicFlaggedEmissionJan02 Site Label:=
  ⟨tag,actualRestoredOwnerSupportJan02 Γ F mult,actualRestoredOwnerFlagsJan02 Γ F,o⟩

end
end Step17Source.Occupied.Marked
