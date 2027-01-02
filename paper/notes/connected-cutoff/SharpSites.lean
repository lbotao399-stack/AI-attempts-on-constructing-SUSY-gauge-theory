import SigmaSites
import OrbitMass

/-! # Specialization of the signed pair criterion to the microscopic sharp law -/
namespace Paper.Occupied
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Skye YM.CF.Scree
noncomputable section

theorem sharpLaw_sigmaMoment_sites (N : ℕ+) (clip : RG.Clip) (β t : ℝ)
    (hs : t ≤ 1/2000) (j : ℕ) :
    sigmaMoment (opposite N) (sharpLaw N clip β t) j =
      ∑ v : Fin j → Paper.Lattice N × Bool,
        sigmaSiteMoment (opposite N) (sharpLaw N clip β t) v :=
  sigmaMoment_sites _ (sharpLaw_regular N clip β t hs) j

theorem sharpLaw_mass_ratio_sites (N : ℕ+) (clip : RG.Clip) (β t : ℝ)
    (hn : 2 ≤ N.val) (ht : 0 < t) (hs : t ≤ 1/2000)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hkN : K ≤ (N.val:ℝ)) (haN : 2 * A * Real.exp 1 ≤ (N.val:ℝ))
    (hb : ∀ j : ℕ, 0 < j → j ≤ 6 * N.val^4 → ∀ v : Fin j → Paper.Lattice N × Bool,
      ‖sigmaSiteMoment (opposite N) (sharpLaw N clip β t) v‖ ≤ K * (A * (j:ℝ))^j) :
    massPartition (opposite N) (sharpLaw N clip β t) (((N.val:ℝ)^7)⁻¹) /
      massPartition (opposite N) (sharpLaw N clip β t) 0 ≤ 2 :=
  mass_ratio_site_growth _ (sharpLaw_regular N clip β t hs)
    (sharpLaw_vacuum N clip β t ht hs) hn hk ha (d:=1) (b:=1)
    (by simpa using hkN) (by simpa using haN) hb

end
end Paper.Occupied
