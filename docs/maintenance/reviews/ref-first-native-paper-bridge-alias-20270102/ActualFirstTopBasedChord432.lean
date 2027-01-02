import ActualFirstSignedPhysicalStoredRead432
import ActualOwnerOriginalHeldHaar432
import OriginalActualRepairPathCompatibility851

/-! Minimal actual Paper/native chord bridge and signed unit
transition. No new group trace identity or changed physical law. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {K:ℕ+}

theorem actualFirstSignedSiteUnit432(h:ActualFirstSignedChannel432)
    (x:Paper.Lattice K)(i:Fin 4):
    actualFirstSignedSite432 h (x+Paper.unitStep i)=
      actualFirstSignedSite432 h x+
        (if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i)):=by
  rw [actualFirstSignedSiteAdd432,actualFirstSignedSiteStep432]

theorem actualTopPaperChordConjugate432 (u w:Paper.SU2):
    chord (sourceLink (w*u*w⁻¹))=chord (sourceLink u):=by
  let e:=HeldHaar.ownerSourceMulEquiv
  change chord (e (w*u*w⁻¹))=chord (e u)
  rw [e.map_mul,e.map_mul,e.map_inv,chordConj]

end
end Step17Source.Occupied.HardTwo
