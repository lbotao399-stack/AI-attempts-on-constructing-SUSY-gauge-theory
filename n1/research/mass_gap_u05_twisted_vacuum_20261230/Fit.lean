import TwistedVacuum.Target
import TwistedVacuum.Steps
import TwistedVacuum.Bra

/-! An alternative sufficient criterion with only local estimates and a terminal integral representation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily}
variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
variable [∀ s N, NormedSpace ℂ (X s N)]

structure Fit {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)] (q : Scale) (S : Disk fam) (i : ℕ) (δ : ℝ) where
  a : Arrays X
  b : Arrays X
  p : Arrays X
  r : Arrays X
  extract : Extraction q X
  path : Schedule
  scalar : ℕ → ℝ
  errors : ℕ → ℕ → ℝ
  local_updates : Feedback errors
  measured : ∀ s N, s ≤ N → dist (a s N) (b s N) ≤ errors s N
  original : SeamSteps q a p
  auxiliary : SeamSteps q b r
  common : PairSteps q errors p r
  first : PairingBounds a b (normalized (S.w δ i) (ZA fam δ i))
    (normalized scalar (path.A (fam.tr δ) i))
  second : PairingBounds p r
    (withShift (S.w δ i) (extract.sum a p) (ZP fam δ i))
    (withShift scalar (extract.sum b r) (path.P (fam.tr δ) i))

variable {q : Scale} {S : Disk fam} {i : ℕ} {δ : ℝ}

def Fit.inputs (d : Fit (X := X) q S i δ) : Inputs (X := X) q S i δ where
  originalA := d.a
  auxiliaryA := d.b
  originalP := d.p
  auxiliaryP := d.r
  extract := d.extract
  path := d.path
  scalar := d.scalar
  comparison := d.local_updates.close d.measured
  seam := d.original.winding
  other_seam := d.auxiliary.winding
  same_step := d.common.common d.local_updates
  terminalA := d.first.stable.1
  terminalP := d.second.stable.1
  sizeP := d.second.stable.2

def PacketBounds (S : Disk fam) : Prop :=
  ∀ i, ∀ δ ∈ fam.I, ∃ (q : Scale) (Y : ℕ → ℕ → Type)
    (_ : ∀ s N, NormedAddCommGroup (Y s N)) (_ : ∀ s N, NormedSpace ℂ (Y s N)),
    Nonempty (Fit (X := Y) q S i δ)

theorem packet_bounds (S : Disk fam) (h : PacketBounds S) : LocalBounds S := by
  intro i δ hδ
  obtain ⟨q,Y,g,l,⟨d⟩⟩ := h i δ hδ
  exact ⟨q,Y,inferInstance,⟨d.inputs⟩⟩

theorem analytic_twist (S : Disk fam) (h : PacketBounds S) :
    LatticeDag.Energy.TwistBound S :=
  twist_bound S (packet_bounds S h)

#print axioms TwistedVacuum.Fit
#print axioms TwistedVacuum.Fit.inputs
#print axioms TwistedVacuum.PacketBounds
#print axioms TwistedVacuum.packet_bounds
#print axioms TwistedVacuum.analytic_twist

end TwistedVacuum
end
