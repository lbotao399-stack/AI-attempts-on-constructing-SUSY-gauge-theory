import ActualKernelReindex
import Paper.Step02
import XuGap.ActualU1GaugeAdmissionU01

/-! Fresh top canonical record guard on the original Paper
stored coordinates. The historical module of this name is not
available in the reviewed tracked tree. Reconstruction from
the original all-incident-site Bad predicate and its complete
negative-query donor, and the consumer
B7ActualOldOutputRawUnitSclNumericalReadAgreement432.
This is a fresh pre-fit source candidate, not a historical
byte-identity or native replay claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

abbrev ActualTopFlagFace432 (N:ℕ+) := Paper.Lattice N × Fin 4 × Fin 4

/-- Four literal vertices of one positive stored plaquette. -/
def actualTopFlagFaceVertices432(p:ActualTopFlagFace432 N):
    Finset (Paper.Lattice N) :=
  {p.1,p.1+Paper.unitStep p.2.1,p.1+Paper.unitStep p.2.2,
   p.1+Paper.unitStep p.2.1+Paper.unitStep p.2.2}

/-- Four literal positive stored links, including the two
traversed with inverse orientation. -/
def actualTopFlagFaceLinks432(p:ActualTopFlagFace432 N):
    Finset (Paper.Lattice N×Fin 4) :=
  {(p.1,p.2.1),(p.1+Paper.unitStep p.2.1,p.2.2),
   (p.1+Paper.unitStep p.2.2,p.2.1),(p.1,p.2.2)}

/-- Complete incident positive-face roster of the DECLARED
original record support X, not a subset selected by its numeric
value, and not merely plaquette anchors inside X. -/
def actualTopFlagFaces432(X:Finset (Paper.Lattice N)):
    Finset (ActualTopFlagFace432 N) := by
  classical
  exact Finset.univ.filter (fun p =>
    p.2.1<p.2.2 ∧ ¬Disjoint (actualTopFlagFaceVertices432 p) X)

/-- The original guard's complete numerical read registry.
Every negative answer is retained without evaluating U. -/
def actualTopFlagQueryReads432 (X:Finset (Paper.Lattice N)):
    Finset (Paper.Lattice N×Fin 4) :=
  (actualTopFlagFaces432 X).biUnion actualTopFlagFaceLinks432

/-- The top kept record is on the same good domain
Bad(U)∩X=∅, with the actual original fundamental chord
and strict bad test (threshold equality is good). -/
def actualTopGood432 (U:Paper.GaugeField N)(t:ℝ)
    (X:Finset (Paper.Lattice N)):Prop :=
  ∀p∈actualTopFlagFaces432 X,
    chord (sourceLink (Paper.plaquette U p.1 p.2.1 p.2.2))≤t

theorem actualTopFlagFaceReadAgreement432
    (U V:Paper.GaugeField N)(p:ActualTopFlagFace432 N)
    (h:∀e∈actualTopFlagFaceLinks432 p,U e=V e):
    Paper.plaquette U p.1 p.2.1 p.2.2=
      Paper.plaquette V p.1 p.2.1 p.2.2 := by
  have h0:=h (p.1,p.2.1) (by simp [actualTopFlagFaceLinks432])
  have h1:=h (p.1+Paper.unitStep p.2.1,p.2.2)
    (by simp [actualTopFlagFaceLinks432])
  have h2:=h (p.1+Paper.unitStep p.2.2,p.2.1)
    (by simp [actualTopFlagFaceLinks432])
  have h3:=h (p.1,p.2.2) (by simp [actualTopFlagFaceLinks432])
  unfold Paper.plaquette
  rw [h0,h1,h2,h3]

/-- Source-level consumer of the exact incident stored links. -/
theorem actualTopGood_readAgreement432
    (U V:Paper.GaugeField N)(t:ℝ)(X:Finset (Paper.Lattice N))
    (h:∀e∈actualTopFlagQueryReads432 X,U e=V e):
    actualTopGood432 U t X=actualTopGood432 V t X := by
  classical
  have hp:∀p∈actualTopFlagFaces432 X,
      Paper.plaquette U p.1 p.2.1 p.2.2=
        Paper.plaquette V p.1 p.2.1 p.2.2 := by
    intro p hm
    apply actualTopFlagFaceReadAgreement432 U V p
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨p,hm,he⟩)
  unfold actualTopGood432
  apply propext
  constructor
  · intro hu p hm
    rw [←hp p hm]
    exact hu p hm
  · intro hv p hm
    rw [hp p hm]
    exact hv p hm

end
end Step17Source.Occupied.Marked
