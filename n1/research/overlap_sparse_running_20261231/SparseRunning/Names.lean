import SparseRunning.OnePair

/-! Recover the input on the designated names from a readout on any representatives. The equality is proved in the selected limit only. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SparseRunning

variable {P : Programme} {E : Euclid P} {n : Names}

theorem names_agree (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (names : Named P n)
    (s : Selection P.R) {V Vb} (v : (P.limit s).read V = (P.limit s).T.φ)
    (w : (P.limit s).read Vb = (P.limit s).T.φb)
    {f g : Test} (o : TimeOrdered ![f,g]) (h : ℝ) :
    observe s.S V Vb f g h = observe s.S n.φ n.φb f g h := by
  have B := built l c chosen s
  obtain ⟨e,he,hω⟩ := ChargeWitness.exists_limitA words s B
  have R := rep_of_limit words s B strictMono_id he hω
  funext m
  have ord := timeOrdered_dilate o (radius_pos h m)
  simp only [observe]
  rw [value B R V Vb ord, value B R n.φ n.φb ord, v, w, (names s).φ, (names s).φb]

theorem native_iff (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (names : Named P n) (fr : ShortDistanceFrame freeM P) :
    NativePair P n ↔ ProbeWitness P := by
  refine ⟨from_native l c chosen fr names,?_⟩
  intro t s e
  obtain ⟨f,g,o,V,Vb,v,w,h,hp,z⟩ := t s e
  rw [names_agree l c chosen words names s v w o h] at z
  exact ⟨f,g,o,h,hp,(raw_iff _ _ _ _ _ _ _ o _).mpr
    ⟨restrict_blocks z.1 (min_le_left _ _),z.2⟩⟩

end SparseRunning

#print axioms SparseRunning.names_agree
#print axioms SparseRunning.native_iff
