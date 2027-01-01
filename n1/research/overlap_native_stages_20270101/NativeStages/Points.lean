import NativeStages.Reindex

/-! Lattice facts pull back, while derivatives and the null identities for lifted rotations push forward on the identical point functions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
variable {p : Tendsto m atTop atTop}
variable {G : Selection (program P m p).R → Points}
variable {t : Selection (program P m p).R → Mixture}

theorem facts (h : LatticeFacts (withLimit (program P m p) t)
    ⟨opsOf (moves (P := P) p op),G⟩) :
    LatticeFacts (withLimit P (pull P p t)) ⟨opsOf op,pull P p G⟩ where
  points := fun s => h.points ((old P p).symm s)
  trans := fun s => h.trans ((old P p).symm s)
  rot := fun s => h.rot ((old P p).symm s)
  der := fun s => h.der ((old P p).symm s)
  refl := fun s => h.refl ((old P p).symm s)
  bound := fun s => h.bound ((old P p).symm s)

theorem derivatives (h : Derivatives P ⟨opsOf op,pull P p G⟩) :
    Derivatives (program P m p) ⟨opsOf (moves (P := P) p op),G⟩ :=
  fun s => h (old P p s)

theorem lattice_rotations
    (h : Recon.Quarter.LatticeRotations (P := P) ⟨opsOf op,pull P p G⟩) :
    Recon.Quarter.LatticeRotations (P := program P m p)
      ⟨opsOf (moves (P := P) p op),G⟩ :=
  ⟨fun s => h.quarter (old P p s),fun s => h.reflected (old P p s)⟩

end NativeStages

#print axioms NativeStages.facts
#print axioms NativeStages.derivatives
#print axioms NativeStages.lattice_rotations
