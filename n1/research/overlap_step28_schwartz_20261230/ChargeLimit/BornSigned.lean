import ChargeLimit.BornWindow
import ChargeLimit.CubeBridge

/-! Reading both current columns from the actual signed lattice.
Either the microscopic breaking or its calibrated clover version can
be used. The reference profile does not vary with the cutoff. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open GNS
variable {A C : ℕ → Coefficients} {G : ℕ → Cube.Normalizer}
variable {a b : ℕ → ℂ}

structure Columns (D : Data) (q : 𝓢(Points 2,ℂ)) (a b : ℕ → ℂ) : Prop where
  first : Tendsto a atTop (𝓝 (measurement D 1 0 q))
  second : Tendsto b atTop (𝓝 (measurement D 0 1 q))

def signed (L : Regulators) (hc : IsCutoff L.c) (q : 𝓢(Points 2,ℂ)) (z y : ℂ) :=
  breakingSequence L hc (fun _ => euclideanRows z y) 0 (LatticeWard.first spectator) q

def clover (L : Regulators) (hc : IsCutoff L.c) (G : ℕ → Cube.Normalizer)
    (q : 𝓢(Points 2,ℂ)) (z y : ℂ) :=
  measuredSequence L hc (Cube.family L G z y) 0 (Fin.last 1) (LatticeWard.first spectator) q

lemma signed_limit (hl : L.Scaling) (ht : ConvergesAt L D 2) (hq : TimeOrdered q)
    (z y : ℂ) :
    Tendsto (signed L hl.cutoff q z y) atTop (𝓝 (measurement D z y q)) := by
  have h : Approaches (fun _ => euclideanRows z y) (euclideanRows z y) :=
    fun _ _ _ => tendsto_const_nhds
  unfold signed measurement
  exact breaking_limit hl ht h 0 (LatticeWard.first spectator) hq

theorem signed_columns (hl : L.Scaling) (ht : ConvergesAt L D 2) (hq : TimeOrdered q) :
    Columns D q (signed L hl.cutoff q 1 0) (signed L hl.cutoff q 0 1) :=
  ⟨signed_limit hl ht hq 1 0,signed_limit hl ht hq 0 1⟩

lemma clover_limit (hl : L.Scaling) (ht : ConvergesAt L D 2) (h : Cube.Calibration L G)
    (hq : TimeOrdered q) (z y : ℂ) :
    Tendsto (clover L hl.cutoff G q z y) atTop (𝓝 (measurement D z y q)) := by
  have he := ((compared_iff ht).mp
    (h.both hl ht z y ⟨0,.inl rfl⟩ spectator)).divergence hl
      (fun n => (h.equivariant n).admissible _ _ _) hq
  simp only [divergenceAt,signed_last,place_last] at he
  exact he

theorem clover_columns (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (h : Cube.Calibration L G) (hq : TimeOrdered q) :
    Columns D q (clover L hl.cutoff G q 1 0) (clover L hl.cutoff G q 0 1) :=
  ⟨clover_limit hl ht h hq 1 0,clover_limit hl ht h hq 0 1⟩

end ChargeLimit.Born
