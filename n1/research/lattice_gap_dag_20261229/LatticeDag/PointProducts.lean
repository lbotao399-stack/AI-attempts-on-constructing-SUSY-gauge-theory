import LatticeDag.Ring
import LatticeDag.SectorNodes

/-!
# Products of two fields at points of one time

`Ring.PointProducts` was a leaf, and no note proves its second clause. It follows from two leaves about an arbitrary theory,
`Sectors.FieldAtPoint` and `Sectors.ProductsConverge`. This was found by the reviewer who attacked the leaves (Gemini).
-/

open GoT GoT.Theory LatticeGap

namespace LatticeDag

theorem pointProducts_of_vacua {P : Programme} (fo : P.FieldOperators) (lo : P.GradedLocality) (lr : P.LorentzRestored)
    (fp : Sectors.FieldAtPoint) (pc : Sectors.ProductsConverge) : Ring.PointProducts P := by
  intro s e
  have hF := (fo s).2
  have hS := (lr s e).2.spectrum
  constructor
  · intro V
    choose c hc using fun v w => fp (P.limit s).T hF hS V v w
    exact ⟨fun w v => c v w, fun d hd v w => hc v w d hd⟩
  · intro V W x y hne hx hy
    choose K _ hK using fun v w => pc (P.limit s).T hF (lo s e) hS V W v w
    exact ⟨fun w v => K v w (x, y), fun f g hf hg v w => hK v w x y (hx.trans hy.symm) hne f g hf hg⟩

end LatticeDag
