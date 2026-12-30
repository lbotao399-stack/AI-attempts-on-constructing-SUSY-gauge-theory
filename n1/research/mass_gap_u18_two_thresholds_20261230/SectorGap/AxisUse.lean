import SectorGap.AxisSignal
import SectorGap.AxisTrace
import SectorGap.AxisGram
import SectorGap.AxisCross
import SectorGap.ChargeFacts
import LatticeDag.Split.Charges.Half
import LatticeDag.PairConstant

/-!
# Both tests supplied by three entries

Here the charge identities and the mirror are already available.
The constant chiral pair comes from the two supersymmetry variations.
The mixed scalar–time coefficient vanishes by charge invariance.
The signed leading matrix is then an input to the general ray argument.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag LatticeDag.FieldNodes

variable {P : Programme} {E : Euclid P} {tr : Trajectory} {R : Renormalization tr} {n : Names}

theorem Three.running (h : Three R n) (same : Agrees P.R R) (l : LatticeFacts P E)
    (c : ClosedLeaves) (chosen : Chosen P E) (nm : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (fact : ChargeFacts P)
    (d : Action.NameDims n) (mir : ∀ s, Action.MirrorT (P.limit s).T)
    (charge : ∀ s, ∃ ch, Ring.ChargeSymmetry (P.limit s).T ch ∧
      ∀ μ α, ch ((P.limit s).T.Jb μ α) = Complex.I • (P.limit s).T.Jb μ α) :
    ∀ s, Nonempty (Point.Steps (Profiles.evaluate (E.G s))) := by
  intro s
  obtain ⟨u,r⟩ := h (same.equiv s)
  have B := built l c chosen s
  have cl := LatticeDag.Xi.clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have m : Mirror (P.limit s).T (LatticeDag.Xi.kernelOf (E.G s) (P.limit s) B.onto) := by
    refine ⟨fun _ hd => reflect B cl (l.refl s) hd,(mir s).φ,?_⟩
    simpa only [Action.sg,if_true,one_smul] using (mir s).R 0
  have e := zero s
  obtain ⟨ξ,p⟩ := PairConstant.twoPoint_of_mixture B.fields (fact.scale s e)
    (fact.algebra s e) (fact.action s e) (fact.chiral s e)
  obtain ⟨_,C,hJ⟩ := charge s
  have cross := cross_vanish B cl (fact.action s e) (fact.chiral s e)
    (fact.algebra s e) (Complex.ofReal_ne_zero.mpr (fact.scale s e).a_pos.ne')
    (fact.variations s e) C hJ 0
  have t := r.trace (l.points s) B (nm s) cl (fact.chiral s e) m p cross
  exact t.steps (u.valid d.φ d.φb d.R) (l.trans s)

theorem Signal.running (h : Signal R n) (same : Agrees P.R R) (l : LatticeFacts P E)
    (c : ClosedLeaves) (chosen : Chosen P E) (nm : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (fact : ChargeFacts P)
    (d : Action.NameDims n) (mir : ∀ s, Action.MirrorT (P.limit s).T)
    (charge : ∀ s, ∃ ch, Ring.ChargeSymmetry (P.limit s).T ch ∧
      ∀ μ α, ch ((P.limit s).T.Jb μ α) = Complex.I • (P.limit s).T.Jb μ α) :
    ∀ s, Nonempty (Point.Steps (Profiles.evaluate (E.G s))) := by
  rcases h with f|r
  · exact f.running same l c chosen nm zero fact d mir charge
  · exact r.running same l

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Three.running
#print axioms SectorGap.AxisTest.Signal.running
