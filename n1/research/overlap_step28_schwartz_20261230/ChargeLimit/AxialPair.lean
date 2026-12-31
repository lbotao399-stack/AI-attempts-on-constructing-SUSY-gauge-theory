import ChargeLimit.AxialDichotomy
import ChargeLimit.EuclideanConstruction
import ChargeLimit.LatticeComparison

/-! No concentration estimate on a reflected four-point function
is needed under the axial hypothesis on the vacuum generators.
All sectors then agree on the unconnected bilinear pair at every
scale. The individual one-point terms may have opposite signs. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical GNS Tubes

structure AxialLimit (L : Regulators) : Prop where
  converges : L.Converges
  protected_ : Finite.Protected L
  regular : Ordered.Regular L.table
  spectral : SpectralMoments L.table.moment
  frame : AxialFrame L.table.moment

namespace AxialLimit
variable {L : Regulators} {b r : ℝ} {g : Test} {k : ℕ}
  (h : AxialLimit L)
include h

theorem zeros : AxialZeros L.table.moment := axial_zeros h.protected_ h.converges

theorem aggregate : AggregateLimit L 2 :=
  ⟨h.converges,h.regular,h.spectral,h.frame.rank_two h.zeros h.spectral⟩

theorem common (A : Split L.table.moment k) (hg : Before g) (hr : 0 < r)
    (i : Fin A.n) : pairAt (A.tables i) g b r = pairAt L.table g b r := by
  have he (j : Fin A.n) :
      pairAt (A.tables j) g b r = samplePair L.table.moment hg.boundaryTest b r := by
    rw [(A.table j).pair_eq hg hr,A.number,samplePair,A.diagonal_common h.frame h.zeros]
    rfl
  have ha : AggregateLimit L k := ⟨h.converges,h.regular,h.spectral,A.rank_iff.mpr A.bound⟩
  have hh : MeanValue A.law (fun j => pairAt (A.tables j) g b r) (pairAt L.table g b r) :=
    ((ha.signed A).mean_read pairLabels _ (scaled_order hg hr).ordered2).scale _
  rw [← hh.mean,funext he,he,integral_const]
  simp

end AxialLimit
end ChargeLimit.Ordered
