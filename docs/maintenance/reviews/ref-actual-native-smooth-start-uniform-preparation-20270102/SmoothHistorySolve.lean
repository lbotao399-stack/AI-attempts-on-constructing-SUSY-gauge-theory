import SmoothHistory

noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye
open YM.Push.SectorMeasure (Chi)
open YM.CF.Py.Rate.Branch
variable {P : Setting} {m : ℕ+} {k : ℕ}

/-- The literal existing solver: no separate terminal or marked fit. -/
theorem smoothHistory_ofBon (H:Ladder P m k)
    (F : ℂ → Pair (Corr (H.side k)))
    (a : (branchFor H F).Bon P.J Chi.canonical P.h P.δ P.delay) :
    Nonempty (SmoothHistory P m k) := by
  obtain ⟨b, hb⟩ := Branch.existsSolve P.H a (z:=0)
    (by rw [abs_zero]; exact Branch.Rx_pos (a.prices _ le_rfl).grade)
  exact ⟨⟨H,F,b,a,hb⟩⟩
end Paper
end
