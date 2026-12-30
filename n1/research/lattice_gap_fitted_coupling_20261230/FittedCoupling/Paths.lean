import FittedCoupling.Readings

/-!
# Local propagation of an admissible path and its reflection

The reflected path need not be holomorphic. The labels are evaluated
only in the two allowed domains, including at reflected arguments.
-/

noncomputable section

open Set

namespace FittedCoupling

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]

/-- Joint assertion for the original path and evaluation at its reflected
trial. This formulation needs no complex extension of a hard selector. -/
structure Tracks {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    (U : Set ℂ) (D : Set A) (f g : ℂ → A) : Prop where
  maps : MapsTo f U D
  hol : DifferentiableOn ℂ f U
  reflected : ∀ z ∈ U, g z = star (f z)

variable {U : Set ℂ} {D : Set A} {B : Set E} {f g : ℂ → A}

theorem tracks_pair {e e' : ℂ → E} (h : Tracks U D f g) (k : Tracks U B e e') :
    Tracks U (D ×ˢ B) (fun z => (f z, e z)) (fun z => (g z, e' z)) where
  maps _ hz := ⟨h.maps hz, k.maps hz⟩
  hol := h.hol.prodMk k.hol
  reflected z hz := Prod.ext (h.reflected z hz) (k.reflected z hz)

theorem tracks_replace {f' g' : ℂ → A} (h : Tracks U D f g)
    (he : EqOn f' f U) (he' : EqOn g' g U) : Tracks U D f' g' where
  maps _ hz := he hz ▸ h.maps hz
  hol := h.hol.congr he
  reflected z hz := by rw [he hz, he' hz, h.reflected z hz]

/-- A norm budget plus the remaining invariants, such as covariance,
short zeros and fixed support requirements. -/
structure Room (E : Type*) [Star E] where
  allowed : Set E
  real : MapsTo star allowed allowed
  budget : ℝ

def Room.domain (w : Room E) : Set E := {e | e ∈ w.allowed ∧ ‖e‖ ≤ w.budget}

omit [NormedSpace ℂ E] in
theorem room_reflect [NormedStarGroup E] (w : Room E) :
    MapsTo star w.domain w.domain := by
  intro e he
  exact ⟨w.real he.1, by rw [norm_star]; exact he.2⟩

/-- Local reentry checked on one step, with the norm paid by finite
lists. No statement about a composition appears in this input. -/
structure Entry {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
    (D : Set A) (w : Room E) where
  labels : Labels A E D
  price : labels.cap ≤ w.budget
  invariants : MapsTo labels.value D w.allowed

theorem entry_tracks [CompleteSpace E] [ContinuousStar E] {w : Room E}
    (a : Entry D w) (ho : IsOpen U) (h : Tracks U D f g) :
    Tracks U w.domain (fun z => a.labels.value (f z)) (fun z => a.labels.value (g z)) where
  maps _ hz := ⟨a.invariants (h.maps hz), (value_bound a.labels (h.maps hz)).trans a.price⟩
  hol := value_holomorphic a.labels ho h.hol h.maps
  reflected z hz := by
    rw [h.reflected z hz]
    exact value_reflect a.labels (h.maps hz)

theorem reading_tracks (R : Readings A D) (ho : IsOpen U) (h : Tracks U D f g)
    {d : ℝ} (hd : R.price ≤ d) :
    Tracks U {v : ℂ | ‖v‖ ≤ d} (fun z => R.delta (f z)) (fun z => R.delta (g z)) where
  maps _ hz := (reading_bound R (h.maps hz)).trans hd
  hol := reading_holomorphic R ho h.hol h.maps
  reflected z hz := by
    rw [h.reflected z hz]
    exact reading_reflect R (h.maps hz)

end FittedCoupling

#print axioms FittedCoupling.tracks_pair
#print axioms FittedCoupling.tracks_replace
#print axioms FittedCoupling.room_reflect
#print axioms FittedCoupling.entry_tracks
#print axioms FittedCoupling.reading_tracks
