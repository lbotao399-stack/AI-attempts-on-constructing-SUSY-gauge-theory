import OriginalActualSixPhysicalRows851

set_option maxRecDepth 5000
set_option maxHeartbeats 500000
namespace XuGap.ActualEnergyOccurrence851
open ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K A H:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H]
  [DecidableEq C]

/-- The six distinct physical anchored row types of primary (10.9).
A complement scalar index may carry its own orientation/component;
its actual position is not confused with a defect anchor. -/
abbrev RawRow (F B C K:Type) := F ⊕ (B ⊕ (C ⊕ (C ⊕ (K ⊕ C))))

def rawValue (D:Rows F B C K) : RawRow F B C K→ℝ
  | .inl p => fineEnergy D p
  | .inr (.inl b) => noiseEnergy D b
  | .inr (.inr (.inl q)) => coarseEnergy D q
  | .inr (.inr (.inr (.inl q))) => mismatchEnergy D q
  | .inr (.inr (.inr (.inr (.inl k)))) => complementEnergy D k
  | .inr (.inr (.inr (.inr (.inr q)))) => defectEnergy D q

def rawAnchor {X:Type} (fine:F→X)(noise:B→X)(coarse:C→X)(compl:K→X):RawRow F B C K→X
  | .inl p=>fine p
  | .inr (.inl b)=>noise b
  | .inr (.inr (.inl q))=>coarse q
  | .inr (.inr (.inr (.inl q)))=>coarse q
  | .inr (.inr (.inr (.inr (.inl k))))=>compl k
  | .inr (.inr (.inr (.inr (.inr q))))=>coarse q

/-- All raw labels are literal (10.9); target identity is full clipped
input-base + noise − output-base, never the signed absolute sum. -/
theorem rawAllRows (D:Rows F B C K):
    ∑ l:RawRow F B C K,rawValue D l =
      (∑ p,fineBase D p)+(∑ b,noiseBase D b)-(∑ q,coarseBase D q) := by
  rw [←sixRows_identity D]
  simp only [Fintype.sum_sum_type,rawValue]
  ring

/-- The original (11.1) energy labels distinguish raw (10.9),
subtracted original selected (10.15), and positive original mean
square from (11.2).  A is precisely actual physical scalar parented
selected affine-row roster; H labels original channels. -/
abbrev EnergyRow (H F B C K A:Type) := H × (RawRow F B C K ⊕ (A ⊕ A))

def energyAnchor {X:Type} (fine:H→F→X)(noise:H→B→X)(coarse:H→C→X)(compl:H→K→X)
    (affine:H→A→X) (l:EnergyRow H F B C K A):X :=
  match l.2 with
  | .inl p=>rawAnchor (fine l.1) (noise l.1) (coarse l.1) (compl l.1) p
  | .inr (.inl a)=>affine l.1 a
  | .inr (.inr a)=>affine l.1 a

/-- One original common negative logarithm coefficient: raw channel
weights occur only there; each weighted affine amplitude already
contains sqrt(weight) from actual (10.15). No repeated weight. The
same physical selected mask is used for both actual and mean rows. -/
def energyValue (D:H→Rows F B C K) (w:H→ℝ) (selected:H→A→Bool)
    (current mean:H→A→ℝ) (l:EnergyRow H F B C K A):ℝ :=
  match l.2 with
  | .inl p=>w l.1*rawValue (D l.1) p
  | .inr (.inl a)=>if selected l.1 a then -(current l.1 a)^2/2 else 0
  | .inr (.inr a)=>if selected l.1 a then (mean l.1 a)^2/2 else 0

/-- The exact numerical physical energy in the actual component
support. Both halves of (11.2) keep original row anchors; selected
mean positive contribution cannot be discarded before label ownership. -/
def ownerEnergy {X:Type} (own:X→Bool) (anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(current mean:H→A→ℝ):ℝ :=
  ∑ l:EnergyRow H F B C K A, if own (anchor l) then energyValue D w selected current mean l else 0

end
end XuGap.ActualEnergyOccurrence851
#print axioms XuGap.ActualEnergyOccurrence851.rawAllRows
