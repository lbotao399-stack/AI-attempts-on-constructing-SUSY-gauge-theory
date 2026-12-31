import TargetReconstruction.Energy.Family.Select

/-! `SelectionReal` is `SelectionFamily` for a family that does not depend on `l`. -/

namespace TargetReconstruction.Energy

theorem selectionReal : SelectionReal := by
  intro X h
  obtain ⟨M, hM⟩ := h.size
  obtain ⟨A, hA⟩ := h.floor
  obtain ⟨c, hc, D, hD⟩ := h.rate
  exact selectionFamily ⟨X.R, X.lo, X.hi, X.C₁, X.k, X.K, X.V, fun _ => X.F, fun _ => X.FP, fun _ => X.b, fun _ => X.q⟩
    { R := h.R, lo := h.lo, hi := h.hi, C₁ := h.C₁, space := h.space, one := h.one, volume := h.volume
      size := ⟨M, fun _ => hM⟩
      real := fun _ => h.real
      ratio := fun _ => h.ratio
      twist := fun _ => h.twist
      floor := ⟨A, fun _ => hA⟩
      smooth := fun _ => h.smooth
      rate := ⟨c, hc, D, fun _ => hD⟩
      same := fun _ => h.same
      shift := fun _ => h.shift
      sign := fun _ => h.sign }

end TargetReconstruction.Energy
