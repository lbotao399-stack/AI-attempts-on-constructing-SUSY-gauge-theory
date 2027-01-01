import LatticeLinks.Words

/-! How the index modulo four enters the root theorem in place of the leaf `ChargeTwo`.

`LatticeLinks.four` (#2815) is the index theorem on one finite lattice: wherever the weight of the gauge field is not zero, the index of the overlap operator is divisible by four. `LatticeLinks.support` says this for every lattice of a trajectory.

`LateEach` is a condition on one map only, the renormalization `o.R0` of the ordered fields at gluino mass zero: for each generator `W` and each fourth root of unity `c`, the lattice field of the projection of `W` to the eigenvalue `c` of the quarter turn is, for late periods and late cutoffs, an eigenvector of the quarter turn of the letters with the same eigenvalue. The pair of bounds may depend on `W`. Nothing is asked of the maps `D.R`, `P.R`, and no rate is asked.

`of_support` is a theorem of OrderedIndex (#2789); here it is only applied to the finitely many generators of one given word. `LatticeLinks.charge` is the same conclusion when one pair of bounds serves all generators. -/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory OrderedIndex
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
namespace IndexRoot

/-- The condition on the map, one generator at a time. -/
def LateEach {tr : Trajectory} (R : Renormalization tr) (G : Set Label) : Prop :=
  ∀ W ∈ G, Late R {W}

variable {tr : Trajectory} {R : Renormalization tr} {G : Set Label}

theorem LateEach.of_late (h : Late R G) : LateEach R G := by
  intro W hW
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hN
  intro V hV
  rw [mem_singleton_iff.mp hV]
  exact hN W hW

/-- A map that commutes with the quarter turn on every lattice satisfies the condition. -/
theorem LateEach.of_aligned (h : Aligned R) (G : Set Label) : LateEach R G :=
  .of_late (h.late G)

/-- Finitely many generators have common bounds. -/
theorem LateEach.range (h : LateEach R G) {k : ℕ} {W : Fin k → Label} (hW : ∀ j, W j ∈ G) :
    Late R (Set.range W) := by
  have a := eventually_all.mpr fun j => h (W j) (hW j)
  filter_upwards [a] with i hi
  filter_upwards [eventually_all.mpr hi] with N hN
  rintro _ ⟨j, rfl⟩
  exact hN j (W j) (mem_singleton _)

/-- The former leaf from the index theorem and the condition on the map. -/
theorem chargeTwo_of_index {P : Programme} {o : Ordered.Fields P} {G : Set Label}
    (m : LateEach o.R0 G) : ChargeTwo P G (zeroWords o) := by
  intro s k hk V f z hf h hz
  choose W hW e using fun j => (h j).2
  exact of_support (m.range hW) (LatticeLinks.support P.tr) s k hk V f z hf
    (fun j => ⟨(h j).1, W j, mem_range_self j, e j⟩) hz

end IndexRoot

#print axioms IndexRoot.LateEach.of_aligned
#print axioms IndexRoot.chargeTwo_of_index
