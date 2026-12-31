import SparseRunning.Probe
import SparseRunning.Dimension

/-! A single ordered pair on a geometric grid. The fields, tests and log step are fixed within each selected theory. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
namespace SparseRunning

def observe (s : Schwinger) (V Vb : Label) (f g : Test) (h : ℝ) (n : ℕ) : ℂ :=
  let r := radius h n
  ((r : ℂ) ^ 2)⁻¹ * s 2 ![V, Vb] ![dilate r f, dilate r g]

def GridWitness (d : Theory → ℕ) (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∃ f g : Test, TimeOrdered ![f,g] ∧
      ∃ V Vb, (P.limit s).read V = (P.limit s).T.φ ∧ (P.limit s).read Vb = (P.limit s).T.φb ∧
      ∃ h : ℝ, 0 < h ∧ TraceTest (d (P.limit s).T) (observe s.S V Vb f g h)

abbrev ProbeWitness := GridWitness lengthBound

def NoTraceCancellation (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
   ¬ ((P.limit s).T.rb • (P.limit s).T.F = 0 ∧ (P.limit s).T.r • (P.limit s).T.Fb = 0)

variable {P : Programme} {E : Euclid P}

theorem of_uniform (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (frame : ShortDistanceFrame freeM P) (h : GridWitness (fun _ => 21) P) : ProbeWitness P := by
  intro s e
  obtain ⟨F, _, _, _⟩ := frame s e (built l c chosen s).rotations
  obtain ⟨f,g,o,V,Vb,p,q,t,pos,v,w⟩ := h s e
  exact ⟨f,g,o,V,Vb,p,q,t,pos,restrict_blocks v (uniform F),w⟩

end SparseRunning

#print axioms SparseRunning.of_uniform
