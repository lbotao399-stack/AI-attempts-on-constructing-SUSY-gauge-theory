import Recon.Compose.QuarterSpin
import LatticeDag.Split.Root

/-!
# The two exchanges, for the functions of the words

* `labels_of_quarter`: `RotationsOnLabels` from `LatticeRotations`. The invariance `Turns` of the functions `G` comes from `WordRotationO` and is proved before `full_turn`, so there is no circle.
* `spin_of_quarter`: `CurrentSpinHalf` from `LatticeRotations`, `QuarterCurrent`, `ShortDistanceFrame` and `HalfMultiplet` (only for the dimension of `J`).
-/

noncomputable section

open Matrix Function GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Construct LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM)

namespace Recon.Quarter

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- There are functions of the words that are invariant under all rotations. -/
theorem exists_turns (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o) :
    ∃ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ ∧ SmoothPoints (P := P) ⟨opsOf op, G⟩ ∧ ∀ s, Turns (G s) (opsOf op s) := by
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation (opsOf op) l.renorm.fields (wordRotation_of_ordered near (l.rotation choice box)) (l.kernel choice box)
  exact ⟨G, separatedWordsO near sw, sm, co⟩

/-- At pairwise different points there is one `G`, so the invariance holds for all functions of the words. -/
theorem turns_transfer {E E₀ : Euclid P} (sw : Ordered.SeparatedWordsO P o.R E) (sm : SmoothPoints E) (sw₀ : Ordered.SeparatedWordsO P o.R E₀) (sm₀ : SmoothPoints E₀)
    {s : Selection P.R} {r : Ops} (co : Turns (E₀.G s) r) : Turns (E.G s) r := by
  intro k A B hA hB x x' hx hx' V
  obtain ⟨R, hR⟩ := LatticeDag.Xi.exists_rotation A B hA hB
  have xe : x' = fun j => R (x j) := funext fun j => LatticeDag.Xi.euc_inj ((hx' j).trans (hR _).symm)
  have i' : Injective x' := xe ▸ R.injective.comp hx
  exact (points_unique sw sw₀ sm sm₀ s k _ i').trans ((co k A B hA hB x x' hx hx' V).trans (points_unique sw sw₀ sm sm₀ s k V hx).symm)

/-- The functions of the words are invariant under all rotations. -/
theorem turns_of_words (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (sm : SmoothPoints (P := P) ⟨opsOf op, G⟩) (s) : Turns (G s) (opsOf op s) := by
  obtain ⟨G₀, sw₀, sm₀, co⟩ := exists_turns choice g l
  exact turns_transfer (E := ⟨opsOf op, G⟩) (E₀ := ⟨opsOf op, G₀⟩) sw sm sw₀ sm₀ (co s)

theorem labels_of_quarter (choice : Energy.Choice P.tr) (g : BoundsSplit.Grid D) (l : SmallLattice P op D X n o) {G : Selection P.R → Points}
    (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩) (sm : SmoothPoints (P := P) ⟨opsOf op, G⟩) (h : LatticeRotations (P := P) ⟨opsOf op, G⟩) :
    RotationsOnLabels (P := P) ⟨opsOf op, G⟩ := rotationsOnLabels h (turns_of_words choice g l sw sm)

theorem spin_of_quarter {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (named : Named P n) (d : Action.NameDims n) (h : LatticeRotations E)
    (q : QuarterCurrent n) (half : Action.HalfMultiplet P) (frame : ShortDistanceFrame freeM P) : CurrentSpinHalf P :=
  currentSpinHalf h (built l c ch) named q (fun s e => by
    obtain ⟨a, r, H⟩ := half s e
    obtain ⟨k1, k2, k3⟩ := Action.dims_of_names (built l c ch s) (named s) d
    exact J_dim_of_half H k1.2 k2 k3) frame

end Recon.Quarter
