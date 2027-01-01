import TargetReconstruction.Reconstruction.Nodes

namespace TargetReconstruction.Donor
open Paper GoT LatticeGap

/-- Reversing Euclidean time gives the donor ordering and the same complex points. -/
theorem euclideanCoordinates : EuclideanCoordinates := by
  intro V _ _ G W h k v y hy
  let x : Fin k → E4 := fun j => !₂[-y j 3, -y j 0, -y j 1, -y j 2]
  have hx : ∀ i j, i < j → x i 0 < x j 0 := by
    intro i j hij
    simpa [x] using hy i j hij
  have hp : (fun j => point (x j)) = y := by
    ext j μ
    fin_cases μ <;> simp [point, x]
  have he : euclid x = fun j => toOldC (euclidean y j) := by
    funext j μ
    fin_cases μ <;> simp [euclid, x, toOldC, euclidean, mul_comm]
  rw [← he, h k v x hx, oldPoints, hp]

end TargetReconstruction.Donor
