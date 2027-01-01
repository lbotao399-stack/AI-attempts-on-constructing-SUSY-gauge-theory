import ChiralAlignment.Kernel
import AxialCurrent.Early
import MassScalar.Fixed

/-! The named plus scalar before the supercurrent variation. No stress reading, mixed charge identity, energy shell estimate or charge implementation enters the identification. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {n : Names}

variable {T : Theory}

def Aligned (F : Frame freeM T) : Prop :=
  ∀ (p : T.φ ∈ T.dim 6) (m : T.φb ∈ T.dim 6), Axis F ⟨T.φ,p⟩ ⟨T.φb,m⟩

def Orientation (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T →
    ∃ F : Frame freeM (P.limit s).T, F.Free3 ∧ Aligned F

theorem rotations (o : Orientation P) : ChargeSquare.RotationComparison P := by
  intro s e r
  obtain ⟨_,f,_⟩ := o s e r
  exact f.same

theorem identify (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (dims : NameDims n) (mir : MirrorNames P)
    (words : SeparatedWords P E) (ward : EuclideanWard P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (low : ∀ s, EnergyZero (P.limit s).T → LowJ (P.limit s).T)
    (o : Orientation P) (s : Selection P.R) (e : EnergyZero (P.limit s).T) :
    let T := (P.limit s).T
    (∀ i, T.δb i T.φ = 0) ∧ T.δb 1 T.φb ≠ 0 ∧
    ∀ a b : ℂ, (∀ i, T.δb i (a • T.φ + b • T.φb) = 0) ↔ b = 0 := by
  have c := Recon.closedLeaves
  have B := built l c ch
  have spin := ChargeSquare.spin_from_rotations rot B named curr low (rotations o)
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch words ward cs
  obtain ⟨F,f,h⟩ := o s e (B s).rotations
  have sc := MassScalar.phi_scalar rot s (B s) named k dims.φ f
  have sb := reflected_scalar l c ch mir s e sc
  obtain ⟨⟨p,m⟩,_,d⟩ := dims_of_names (B s) (named s) dims
  have z := kernel f (sp s e) sc sb (d 1 6 _ p).2 (d 1 6 _ m).2 (h p m)
  exact ⟨z.1,z.2,exact_kernel z⟩

end ChiralAlignment

#print axioms ChiralAlignment.rotations
#print axioms ChiralAlignment.identify
