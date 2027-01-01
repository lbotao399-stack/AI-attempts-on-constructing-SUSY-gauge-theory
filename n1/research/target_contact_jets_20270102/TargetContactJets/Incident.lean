import TargetContactJets.Numbers
import TargetContactJets.Select

/-! A Ward term includes its slot assignment and ordered profile factors. Real-linear relations can conjugate the complete term. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
structure Atom (d : ι → ℕ) (m : ℕ) where
  child : ι
  dest : Fin (m+1) → Fin (d child+1)
  degree : ℕ
  factor : Chart (4*m) → ℂ
  hom : RegularFactor degree factor
  flipped : Bool

def orient (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

def rawTerm (a : Atom d m) (W : Functions d) (p : Chart (4*m)) :=
  orient a.flipped (a.factor p * W a.child (merge a.dest p))

def numberTerm (a : Atom d m) (u : Data d) (h : ℤ) (p : Chart (4*m)) :=
  orient a.flipped (a.factor p * cut u a.child (h-a.degree) (merge a.dest p))

theorem term_transfer (a : Atom d m) (W : Functions d)
    (s : ContDiff ℝ ∞ (W a.child)) (h : ℤ) :
    ContDiff ℝ ∞ (rawTerm a W) ∧
    ∀ p, jet h (rawTerm a W) p = numberTerm a (read W) h p := by
  have v : ContDiff ℝ ∞ (fun p => a.factor p * W a.child (merge a.dest p)) :=
    a.hom.1.mul (s.comp (merge a.dest).contDiff)
  unfold rawTerm
  cases b : a.flipped
  · refine ⟨by simpa only [orient,b,Bool.false_eq_true,↓reduceIte] using v,?_⟩
    intro p
    simp only [numberTerm,orient,b,Bool.false_eq_true,↓reduceIte,read_cut]
    exact pullback h a.hom (merge a.dest) s p
  · refine ⟨?_,?_⟩
    · simp only [orient,↓reduceIte]
      exact Complex.conjCLE.contDiff.comp v
    intro p
    simp only [numberTerm,orient,b,↓reduceIte,read_cut]
    rw [jet_conjugate h v,pullback h a.hom (merge a.dest) s]

structure Row (d : ι → ℕ) where
  inputs : ℕ
  width : ℕ
  budget : ℤ
  terms : Fin width → Atom d inputs
  rhs : Chart (4*inputs) → ℂ
  small : Numerical budget rhs

def raw (r : Row d) (W : Functions d) (p : Chart (4*r.inputs)) :=
  ∑ j, rawTerm (r.terms j) W p

def value (r : Row d) (u : Data d) (p : Chart (4*r.inputs)) :=
  ∑ j, numberTerm (r.terms j) u r.budget p

end
end TargetContactJets

#print axioms TargetContactJets.Atom
#print axioms TargetContactJets.orient
#print axioms TargetContactJets.rawTerm
#print axioms TargetContactJets.numberTerm
#print axioms TargetContactJets.term_transfer
#print axioms TargetContactJets.Row
#print axioms TargetContactJets.raw
#print axioms TargetContactJets.value
