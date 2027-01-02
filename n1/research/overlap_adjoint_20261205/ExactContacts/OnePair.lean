import ExactContacts.Quotient
import ExactContacts.Cofinal
import ExactContacts.Axes
import LatticeDag.Split.Fields.PLimits

/-!
# Extracting a single pair without bounds on the words

Detect forbids simultaneous vanishing of all separated tests after
every further restriction. Apply the common-axes lemma only to the
countable majorants. Vanishing there would force vanishing for all
complex tests. This uses neither periodic compactness nor the
existence of any limit theory.
-/

noncomputable section
open Filter Function GoT LatticeGap LatticeGap.Xi LatticeDag.Xi MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} {X : Auxiliary P}
  (a : ∀ᶠ i in atTop, Matched X i)

include a in
theorem positive_probe {p c : ℕ → ℕ} (hp : StrictMono p) (d : Detect X p c) :
    ∃ j : Probes X.d, ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b ≤ ‖X.pair (p (q i)) (c (e N)) (left j) (right j)‖ := by
  obtain ⟨q,e,hq,he,l⟩ := common_axes
    (fun (j : Probes X.d) i N => X.pair (p i) (c N) (left j) (right j))
  by_contra z
  apply d q e hq he
  intro f g s
  obtain ⟨j,u,v⟩ := cofinal (LatticeDag.Split.isOpen_cube _)
    (LatticeDag.Split.isOpen_apart X.d_pos) s
  rcases l j with w | w
  · intro ε r
    filter_upwards [w ε r,(hp.comp hq).tendsto_atTop.eventually a] with i h m
    exact h.mono fun N k => (pair_domination _ m s (probes j) u v).trans_lt k
  exact (z ⟨j,q,e,hq,he,w⟩).elim

/-- The bound concerns one pair in a fixed countable family, common to every
selected lattice. The right side uses the unscaled real Haar integral. -/
def ProbeMargin (X : Auxiliary P) : Prop :=
  ∃ j : Probes X.d, ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
      (X.Z i N * P.tr.a N)^2 * total X i N (left j) (right j)

include a in
theorem probes_of_signal (s : Signal X) : ProbeMargin X := by
  obtain ⟨p,c,hp,hc,d⟩ := s
  obtain ⟨j,q,e,hq,he,b,hb,l⟩ := positive_probe a hp d
  refine ⟨j,b,hb,(rectangles_iff _).mpr ⟨p ∘ q,c ∘ e,hp.comp hq,hc.comp he,?_⟩⟩
  filter_upwards [l,(hp.comp hq).tendsto_atTop.eventually a] with i h m
  exact h.mono fun N w => (pair_lower_iff _ m (probes j) _).mp w

include a in
theorem signal_lower {f g : Test} (t : Profiles X.d f g) {b : ℝ} (hb : 0 < b)
    (r : Rectangles fun i N =>
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
        (X.Z i N * P.tr.a N)^2 * total X i N f g) :
    Signal X := by
  obtain ⟨p,c,hp,hc,l⟩ := (rectangles_iff _).mp r
  refine ⟨p,c,hp,hc,detect_single t.sep hb ?_⟩
  filter_upwards [l,hp.tendsto_atTop.eventually a] with i h m
  exact h.mono fun N w => (pair_lower_iff _ m t _).mpr w

include a in
theorem probe_equivalence : Signal X ↔ ProbeMargin X := by
  refine ⟨probes_of_signal a,?_⟩
  rintro ⟨j,b,hb,w⟩
  exact signal_lower a (probes j) hb w

end ExactContacts.Marked
