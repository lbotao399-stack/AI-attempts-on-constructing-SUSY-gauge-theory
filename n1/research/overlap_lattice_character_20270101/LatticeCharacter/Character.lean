import LatticeCharacter.ReadCurrent

/-! All six clauses for the original character. The only new correlation input here is the separated massless word test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry
open LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Action LatticeDag.Xi
open Recon.Quarter LatticeSymm
namespace LatticeCharacter

variable {P : Programme} {E : Euclid P} {X : Xi.Auxiliary P} {n : Names}

theorem is_charge (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (zero : MassZero X)
    (wi : Invariant X lQuarter) (adj : ∀ s, (E.o s).star = ρ)
    (lr : LatticeRotations E) (t : QuarterCurrent n)
    (pos : PlusName n) (m : MirrorNames n) (a : Named P n)
    (low : ∀ s μ i, (P.limit s).T.J μ i ∈ (P.limit s).T.dim 7) :
    RingSplit.IsCharge X E n lQuarter := by
  refine ⟨lQuarter_four,lQuarter_dim,fun s => quarter_rotation l c chosen words zero wi s (adj s),
    fun _ => by rw [plus_name pos,map_neg],?_,wi⟩
  intro s μ i
  have B := built l c chosen s
  obtain ⟨ch,_,_,hc⟩ := descended l c chosen words zero lQuarter_four wi s
  exact read_mirror m B (adj s) μ i (read_current lr t B (a s) ch hc μ i (low s μ i))

theorem character_iff (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (zero : MassZero X)
    (adj : ∀ s, (E.o s).star = ρ) (lr : LatticeRotations E) (t : QuarterCurrent n)
    (pos : PlusName n) (m : MirrorNames n) (a : Named P n)
    (low : ∀ s μ i, (P.limit s).T.J μ i ∈ (P.limit s).T.dim 7) :
    RingSplit.IsCharge X E n lQuarter ↔ Invariant X lQuarter :=
  ⟨fun h => h.words, fun w => is_charge l c chosen words zero w adj lr t pos m a low⟩

end LatticeCharacter

#print axioms LatticeCharacter.is_charge
#print axioms LatticeCharacter.character_iff
