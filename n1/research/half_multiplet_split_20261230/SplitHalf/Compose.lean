import SplitHalf.Stmt

/-!
# `Action.HalfMultiplet` from the smaller leaf

Where the facts come from in `OpenLeaves.after` (`LatticeOpen/Final.lean`) and `Split/Root.lean`: `rot` is the leaf `latticeRotations`; `B` is
`built f' closed.closed c`; `named` is the choice `Named`;
`dims` and `name` are `l.list.dims` and `l.list.name`; `frame` is the leaf `shortDistanceFrame`; `axial` is the new condition on the names. All are
there before `half` is used.
-/

noncomputable section

open Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)

namespace SplitHalf

variable {P : Programme} {E : Euclid P} {n : Names}

/-- The condition on `R` holds for the choice of the notes. -/
theorem quarterAxial_of_name (N2 : AxialTurn) (h : AxialName n) : QuarterAxial n := by
  obtain ⟨c, h⟩ := h
  intro ρ σ hn ν
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, h, lquarter_mk ρ σ _ (c • axialRaw (ν + 1)) (by rw [h, map_smul]), map_smul, N2 ρ σ hn ν, map_smul, map_smul, smul_comm]

/-- The label of `φ` is invariant under the quarter turns. -/
theorem lquarter_plus (N1 : PlusTurn) (h : LatticeDag.Xi.PlusName n) {ρ σ : Fin 4} (hn : ρ ≠ σ) : lquarter ρ σ n.φ = n.φ := by
  obtain ⟨c, -, h⟩ := h
  refine Subtype.ext ?_
  rw [lquarter_mk ρ σ _ (c • plusRaw) (by rw [h, map_smul]), map_smul, N1 ρ σ hn, map_smul, h]

/-- In the limit theory a lifted quarter turn acts as the lattice does. -/
theorem rot_read (h : LatticeRotations E) {s} (B : Built s.S (E.G s) (E.o s) (P.limit s)) {ρ σ : Fin 4} (hn : ρ ≠ σ) {κ} (l : IsLift ρ σ κ) (V :
    Label) :
    (P.limit s).T.rot κ ((P.limit s).read V) = (P.limit s).read (lquarter ρ σ V) := by
  refine (B.rot κ V).trans (Eq.symm ?_)
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, B.ker]
  exact h.quarter s ρ σ hn κ l V

/-- **The old leaf from the smaller one**, the four nodes and facts of the root. -/
theorem halfMultiplet_of_core (N1 : PlusTurn) (N3 : ScalarOfTurns) (N4 : VectorOfTurns) (core : HalfMultipletCore P) (rot : LatticeRotations E)
    (B : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (named : Named P n) (dims : Action.NameDims n) (name : LatticeDag.Xi.PlusName n) (axial :
        QuarterAxial n)
    (frame : ShortDistanceFrame freeM P) : Action.HalfMultiplet P := by
  intro s e0
  obtain ⟨a, r, h⟩ := core s e0
  obtain ⟨F, f, -, -⟩ := frame s e0 (B s).rotations
  obtain ⟨d1, d2, -⟩ := Action.dims_of_names (B s) (named s) dims
  have up := (B s).spaces.dim_mono (show 6 ≤ 7 by norm_num)
  refine ⟨a, r, ?_, ?_, h.chiral, h.δR, h.J_trace, h.δbJ⟩
  · refine N3 (P.limit s).T F f (B s).rotations _ (up d1.1) fun ρ σ hn κ l => ?_
    change (P.limit s).T.rot κ (P.limit s).T.φ = (P.limit s).T.φ
    rw [← (named s).φ, rot_read rot (B s) hn l, lquarter_plus N1 name hn]
  · refine N4 (P.limit s).T F f (B s).rotations (P.limit s).T.R (fun μ => up (d2 μ)) fun ρ σ hn κ l ν => ?_
    rw [← (named s).R, ← (named s).R, rot_read rot (B s) hn l, axial ρ σ hn ν, map_smul]

/-- The smaller leaf asks less than the old one. -/
theorem core_of_half (h : Action.HalfMultiplet P) : HalfMultipletCore P := fun s e0 =>
  have ⟨a, r, h⟩ := h s e0
  ⟨a, r, h.chiral, h.δR, h.J_trace, h.δbJ⟩

example : ∀ {P : Programme} {E : Euclid P} {n : Names}, PlusTurn → ScalarOfTurns → VectorOfTurns → HalfMultipletCore P → LatticeRotations E →
    (∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) → Named P n → Action.NameDims n → LatticeDag.Xi.PlusName n → QuarterAxial n →
        ShortDistanceFrame freeM P →
    Action.HalfMultiplet P := @halfMultiplet_of_core

end SplitHalf
#print axioms SplitHalf.halfMultiplet_of_core
#print axioms SplitHalf.quarterAxial_of_name
#print axioms SplitHalf.core_of_half
