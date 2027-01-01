import Su2Construction.ThermalStatement
import Su2Spatial.Statement

/-! The spatial subsequence is common to every bounded local Borel
polynomial at each fixed period. The second subsequence is common to
all finite spacetime supports and their norm limits. -/

noncomputable section
open MeasureTheory Filter Topology

namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01

structure InfiniteVolumeLaw : Prop where
  marginals : MarginalLaw
  spatialTests : SpatialTestLaw
  cellTests : CellTestLaw
  closure : QuasilocalLaw
  arbitrary (r : ℕ → FixedRegulator)
      (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
      (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop)
      (β m : ℝ) (hβ : ∀ n, (r n).beta = β) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SpatialLimitLaw (r ∘ φ) m
  thermal (s : FixedRegulator) (m : ℝ) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ), StrictMono u ∧ (∀ t, StrictMono (v t)) ∧
      let R := fun t j => enlarge s (u t) (v t j)
      (∀ t j, (R t j).spacing = s.spacing ∧ (R t j).beta = s.beta ∧
        (R t j).geometry.n.time = 2*(u t+1) ∧ (R t j).geometry.n.space = 2*(v t j+1)) ∧
      spatialFamily R s.beta m ∧ (∀ t, SpatialLimitLaw (R t) m) ∧ ThermalLimitLaw R m

end Thermal.Su2Construction

namespace XuGap.Su2Construction

def ThermodynamicConstruction : Prop :=
  ThermalConstruction ∧ Thermal.Su2Construction.InfiniteVolumeLaw

end XuGap.Su2Construction
end
