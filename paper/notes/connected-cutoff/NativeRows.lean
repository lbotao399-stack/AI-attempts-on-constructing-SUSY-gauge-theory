import ColourSea
import ReturnMap
import VacuumBounds

/-! # The actual initial sea and the oriented target Gaussian

At the initial scale the ket is Spire.changeM and the bra is Dial.mateK.
The insertions below are the ordered bare CAR sources in target coordinates.
The coordinate map is independent of the gauge field. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N a B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}

theorem guard_regular (U : GaugeField (N*2)) (h : Guard (fun i => toE (U i)) δ)
    (hd : δ ≤ 1/2000) : Regular (fermionLinks U) := by
  apply ConnectedCutoff.collar_regular hd
  intro p hp
  have b := h.1 p.1 p.2.1 p.2.2 hp.ne
  rw [around_to] at b
  exact b

theorem ad_links (U : GaugeField (N*2)) (r : Regular (fermionLinks U)) :
    PlaqBound adE (links (fun e => toE (U e))) (1/60) := by
  rw [← links_is] at r
  intro x i j h
  have b := r x i j h
  rw [← around_of] at b
  exact b

def coordinates (c d : Site N) (x : Wave (Single N)) : Wave (Component N) :=
  returnWave (slotEquiv N) (colour N) (colour_co N) (unseam c d x)

theorem coordinates_ref (c d : Site N) :
    coordinates c d (mateK N) = filled (physicalQ N) (physicalJ N) := by
  rw [coordinates,unseam_ref,← transport_reference,return_transport]

variable (P : Grasp Y B δ) (U : GaugeField (Domain a B))
variable (k : P.roundZ ≤ (CSide a B).val) (g : Guard (fun i => toE (U i)) δ)
include k g

theorem coordinates_changeM (cut : Site (CSide a B)) :
    coordinates (northZ a B) cut (changeM P (fun i => toE (U i)) firstM) =
      filled (physicalP cut (fermionLinks U)) (physicalJ (CSide a B)) := by
  have r := guard_regular (N:=CSide a B) U g (by linarith [P.baseY.2.1])
  rw [coordinates,unseam_changeM P _ k g,← transport_spectral cut U
    (plaq_lens P.baseY g) (ad_links U r),return_transport]

/-- No absolute value or square is taken. -/
theorem native_vacuum (cut : Site (CSide a B)) :
    inner ℂ (mateK (CSide a B)) (changeM P (fun i => toE (U i)) firstM) =
      gluinoIntegral cut (fermionLinks U) 0 0 := by
  have r := guard_regular (N:=CSide a B) U g (by linarith [P.baseY.2.1])
  rw [ConnectedCutoff.changeM_vacuum P _ k g cut]
  exact common_vacuum cut U (plaq_lens P.baseY g) (ad_links U r)

theorem native_reading (cut : Site (CSide a B)) (x : Grassmann (CSide a B)) :
    inner ℂ (coordinates (northZ a B) cut (mateK (CSide a B)))
      (acts (rawSource (physicalJ (CSide a B)) (physicalJ_skew _) x)
        (coordinates (northZ a B) cut (changeM P (fun i => toE (U i)) firstM))) *
      massIntegral (CSide a B) =
      berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks U)) * x) := by
  rw [coordinates_ref,coordinates_changeM P U k g cut]
  exact physical_reading _ _ (guard_regular U g (by linarith [P.baseY.2.1])) x

end
end Paper.Occupied
