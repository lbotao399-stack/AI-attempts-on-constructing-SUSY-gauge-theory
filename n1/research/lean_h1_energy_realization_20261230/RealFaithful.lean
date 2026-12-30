import RealAttain
import RealBuffer
import RealFinite
import RealSmoothClaim

/-!
# A single smooth vector detects every non-null energy window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Physical Energy

theorem faithful : Faithful := by
  intro T h e p q
  obtain ⟨M⟩ := model_exists h
  letI := sigma_finite e
  obtain ⟨ν,fin,a,b⟩ := equivalent_finite (ref e)
  obtain ⟨x,w⟩ := (attainable h e p q ν).mpr
    ⟨fin,fun _ m u v => b ((ref_null e m).mpr ⟨u,v⟩)⟩
  have y : M.J.buffer x ∈ T.U.smooth := by
    rw [← M.smooth]
    exact (M.J.buffered x).property
  refine ⟨⟨_,y⟩,_,represents M.toBase (M.J.buffer x),?_⟩
  intro s ms
  rw [same_null M.toBase x ms, ← unique w (represents M.toBase x),← ref_null e ms]
  exact ⟨fun h => a h,fun h => b h⟩

#print axioms GoT.Realization.faithful
end GoT.Realization
