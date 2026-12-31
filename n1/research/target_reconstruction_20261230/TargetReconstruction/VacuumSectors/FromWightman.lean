import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.VacuumSectors.FromWightmanFields
import TargetReconstruction.VacuumSectors.FromWightmanTube

namespace TargetReconstruction.Donor

/-- A regular Wightman theory is the coordinate transform of a donor theory. -/
theorem fromWightman : FromWightman := by
  intro V _ _ o T h r
  obtain ⟨U, Ω, φ, W, e⟩ := Back.data h r
  refine ⟨U, Ω, φ, W, ?_, e⟩
  rw [e] at h r
  have f := Back.fields h r
  exact Back.old h f (Back.continues h f (Back.spectrum h))

end TargetReconstruction.Donor
