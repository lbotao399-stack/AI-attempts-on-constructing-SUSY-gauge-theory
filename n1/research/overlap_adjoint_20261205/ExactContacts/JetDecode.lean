import ExactContacts.JetLift

/-!
# A common cutoff for recovering every label of bounded dimension

The same left inverse works on all large periods at this cutoff.
The ordinary map first has its exact finite contact undone. This
statement concerns coefficient tables, before the field quotient.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.OneMap TotalJets TensorJets
open SectorGap.LocalOrder
namespace ExactContacts.Jet

def readRows (b : Raw →ₗ[ℂ] Label) : Rows →ₗ[ℂ] Label :=
  decode b ∘ₗ collect

def undoRows (a : ℝ) : Module.End ℂ Rows :=
  Finsupp.mapRange.linearMap (Wick.convertAt a)

variable {tr : Trajectory} {R : Renormalization tr} {b : Raw →ₗ[ℂ] Label}

theorem undo_rows (R : Renormalization tr) (i N : ℕ) (V : Label) :
    undoRows (tr.a N) ((ordinary R).ren i N V) = R.ren i N V := by
  apply Finsupp.ext
  intro γ
  exact (Wick.coefficients (ordinary R) i N V γ).symm.trans
    (by rw [transform_ordinary])

theorem Lift.read (h : Lift R) (r : Regular R) (s : Covariant R)
    (a : Represents b) (i N : ℕ) (V : Label) :
    readRows b ((ExactContacts.chosen R).ren i N V) = V :=
  (h.chosen.normal r.chosen (chosen_covariant _ s)).recover split a i N V

theorem Lift.at_width (h : Lift R) (r : Regular R) (s : Covariant R)
    (a : Represents b) (p : Box tr) {k i N : ℕ} (m : k < 6+2*p.width i N) {V : Label}
    (v : V ∈ Label.dim k) :
    readRows b ((p.rows R).ren i N V) = V ∧
    readRows b (undoRows (tr.a N) ((ordinary (p.rows R)).ren i N V)) = V := by
  have e := screened_same p.width (chosen_twice R) m v
  rw [undo_rows,Box.rows,e,h.read r s a]
  exact ⟨rfl,rfl⟩

theorem Lift.uniform (h : Lift R) (r : Regular R) (s : Covariant R)
    (a : Represents b) (p : Box tr) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ i, ∀ V ∈ Label.dim k,
      readRows b ((p.rows R).ren i N V) = V ∧
      readRows b (undoRows (tr.a N) ((ordinary (p.rows R)).ren i N V)) = V := by
  filter_upwards [p.uniform_width k] with N w i V v
  exact h.at_width r s a p (by have := w i; omega) v

end ExactContacts.Jet
