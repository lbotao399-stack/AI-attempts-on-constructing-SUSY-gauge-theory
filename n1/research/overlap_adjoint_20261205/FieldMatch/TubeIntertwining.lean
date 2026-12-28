import TubePoint

/-! # Intertwining each holomorphic field factor on compact test pairs -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable {A : LorentzAction J G} {g : G} {v w : V} {a b : ℝ} {z z' : Tube}

def tubeMatch (A : LorentzAction J G) (g : G) (z z' : Tube) :=
  ∀ p ∈ tubeCone, z p = z' (A.momentum g p)

omit [CompleteSpace H] in
theorem tubeMatch.edge (h : tubeMatch A g z z') (p : FourMomentum) (hp : p ∈ tubeCone)
    (ha : p.1 ≤ d) (hb : (A.momentum g p).1 ≤ e) :
    tubeSymbol (tubeBand d) ((-1/2:ℂ) • z) p =
      tubeSymbol (tubeBand e) ((-1/2:ℂ) • z') (A.momentum g p) := by
  rw [tubeSymbol,tubeSymbol,indicator_of_mem (show p ∈ tubeBand d from ⟨hp,ha⟩),
    indicator_of_mem (show A.momentum g p ∈ tubeBand e from ⟨A.cone _ _ hp,hb⟩),
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h p hp]

omit [CompleteSpace H] in
theorem tubeMatch.middle (h : tubeMatch A g z z') (p : FourMomentum) (hp : p ∈ tubeCone) :
    tubeSymbol tubeCone (tubeHalf z) p = tubeSymbol tubeCone (tubeHalf z') (A.momentum g p) := by
  rw [tubeSymbol,tubeSymbol,indicator_of_mem hp,
    indicator_of_mem (show A.momentum g p ∈ tubeCone from A.cone _ _ hp),tubeHalf,tubeHalf,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h p hp]

theorem tube_left_test (hv : C.contravariant g v w)
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hx : J.cut d x = x) (hx' : J.cut e ((Z₀.action.motion g).W x) = (Z₀.action.motion g).W x)
    (hy : J.cut b y = y) :
    ⟪x,tubeLeft C v d z y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,tubeLeft C w e z' ((Z₀.action.motion g).W y)⟫_ℂ := by
  obtain ⟨b',hy'⟩ := tube_transported_band Z₀.action g hy
  exact tube_pass (tube_left_limit C v d hz) (tube_left_limit C w e hz')
    (tube_compressed_match hv hx hy hx' hy' (tube_band_bounded _ _) (tube_band_bounded _ _)
      (tube_half hz).bounded (tube_half hz').bounded h.edge (fun p hp _ _ => h.middle p hp))

theorem tube_right_test (hv : C.contravariant g v w)
    (hz : tubeInside z) (hz' : tubeInside z') (h : tubeMatch Z₀.action g z z')
    (hy : J.cut d y = y) (hy' : J.cut e ((Z₀.action.motion g).W y) = (Z₀.action.motion g).W y)
    (hx : J.cut a x = x) :
    ⟪x,tubeRight C v d z y⟫_ℂ =
      ⟪(Z₀.action.motion g).W x,tubeRight C w e z' ((Z₀.action.motion g).W y)⟫_ℂ := by
  obtain ⟨a',hx'⟩ := tube_transported_band Z₀.action g hx
  exact tube_pass (tube_right_limit C v d hz) (tube_right_limit C w e hz')
    (tube_compressed_match hv hx hy hx' hy' (tube_half hz).bounded (tube_half hz').bounded
      (tube_band_bounded _ _) (tube_band_bounded _ _) (fun p hp _ _ => h.middle p hp) h.edge)

#print axioms XuGap.EnergyUnits.tubeMatch.edge
#print axioms XuGap.EnergyUnits.tubeMatch.middle
#print axioms XuGap.EnergyUnits.tube_left_test
#print axioms XuGap.EnergyUnits.tube_right_test

end EnergyUnits
end XuGap
