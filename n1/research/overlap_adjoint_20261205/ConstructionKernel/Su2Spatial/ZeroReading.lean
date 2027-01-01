import Su2Spatial.CellPhysical

/-! Normalized, translation invariant readings of the full algebra. The common subsequences are kept fixed in all field variables. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem commonThermal.normalized (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) : zeroTemperature R m 1 = 1 := by
  apply tendsto_nhds_unique (hc.converges hs (cellTest.unit (b:=0)))
  exact tendsto_const_nhds.congr fun t => ((hs.words t).normalized hm).symm

theorem commonThermal.linear (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) (g : cellTest d Q) (z w : ℂ) :
    zeroTemperature R m (z • P + w • Q) = z * zeroTemperature R m P + w * zeroTemperature R m Q := by
  have hu := (h.mono (le_max_left b d)).smul z
  have hv := (g.mono (le_max_right b d)).smul w
  apply tendsto_nhds_unique (hc.converges hs (hu.add hv))
  apply (((hc.converges hs h).const_mul z).add ((hc.converges hs g).const_mul w)).congr
  exact fun t => ((hs.words t).linear h.spatial g.spatial z w).symm

theorem commonThermal.translated (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) {y : CoverSite} (hy : inCell d y) :
    zeroTemperature R m (fun s => moveSource s (Torus.translate y) (P s)) =
    zeroTemperature R m P := by
  apply tendsto_nhds_unique (hc.converges hs (h.translate hy))
  exact (hc.converges hs h).congr fun t => ((hs.words t).translated h.spatial hy.cube).symm

theorem commonThermal.adjoint (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) :
    zeroTemperature R m (fun s => reflected s (P s)) = star (zeroTemperature R m P) := by
  apply tendsto_nhds_unique (hc.converges hs h.reflection)
  exact (hc.converges hs h).star.congr fun t => ((hs.words t).adjoint h.spatial).symm

theorem commonThermal.pair (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) (g : cellTest d Q) :
    Tendsto (fun t => spatialPair (R t) m P Q) atTop (𝓝 (zeroPair R m P Q)) := by
  have u := h.reflection.mono (le_max_left (b+1) d)
  have v := g.mono (le_max_right (b+1) d)
  exact hc.converges hs (P:=fun s => reflected s (P s) * Q s) (u.mul v)

theorem commonThermal.hermitian (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) (g : cellTest d Q) : zeroPair R m P Q = star (zeroPair R m Q P) := by
  apply tendsto_nhds_unique (hc.pair hs h g)
  exact (hc.pair hs g h).star.congr fun t => ((hs.words t).hermitian h.spatial g.spatial).symm

theorem cold_odd (R : ℕ → ℕ → FixedRegulator) (m : ℝ) (hk : Odd k)
    (c : BoxScalar) (x : Fin k → CoverSlot) : zeroTemperature R m (localWord c x) = 0 := by
  unfold zeroTemperature
  simp only [spatial_odd _ _ hk]
  exact tendsto_const_nhds.limUnder_eq

end Thermal.Su2Construction
end
