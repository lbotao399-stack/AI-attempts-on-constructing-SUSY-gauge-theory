import XuGap.Sprint18FundamentalWalk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi

/-!
Each occurrence has both a row and a physical site. Parallel occurrences
are retained. Haar center signs use the two-element group. The proof
works for arbitrary finite groups and uses a detector on the full array,
so there is no independence premise on rows after tying the site reads.
-/

namespace XuGap.Sprint18

variable {I R V G : Type*} [Group G]
variable (row : I → R) (site : I → V) (ε : I → G)

def Factorable : Prop :=
  ∃ (a : R → G) (b : V → G), ∀ i, ε i = a (row i) * b (site i)

def RowInvariant {Y : Type*} (F : (I → G) → Y) : Prop :=
  ∀ (a : R → G) (η : I → G), F (fun i => a (row i) * η i) = F η

theorem row_change (a : R → G) :
    Factorable row site (fun i => a (row i) * ε i) ↔ Factorable row site ε := by
  constructor
  · rintro ⟨c, b, h⟩
    refine ⟨fun r => (a r)⁻¹ * c r, b, fun i => ?_⟩
    rw [mul_assoc, ← h i, inv_mul_cancel_left]
  · rintro ⟨c, b, h⟩
    refine ⟨fun r => a r * c r, b, fun i => ?_⟩
    simp only [h, mul_assoc]

theorem site_change (σ : V → G) :
    Factorable row site (fun i => ε i * σ (site i)) ↔ Factorable row site ε := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, fun v => c v * (σ v)⁻¹, fun i => ?_⟩
    rw [← mul_assoc, ← h i, mul_inv_cancel_right]
  · rintro ⟨a, c, h⟩
    refine ⟨a, fun v => c v * σ v, fun i => ?_⟩
    simp only [h, mul_assoc]

/-- Same row and site, different occurrence numbers. A conflicting
twist violates the universal test already on these two reads. -/
theorem parallel_obstruction {i j : I} (hr : row i = row j)
    (hv : site i = site j) (he : ε i ≠ ε j) : ¬ Factorable row site ε := by
  rintro ⟨a, b, h⟩
  exact he (by rw [h i, h j, hr, hv])

/-- For row-invariant observables a second shift per row is harmless. -/
theorem tied_sum [Fintype (V → G)] {Y : Type*} [AddCommMonoid Y]
    (F : (I → G) → Y) (hF : RowInvariant row F) (he : Factorable row site ε) :
    (∑ σ : V → G, F (fun i => ε i * σ (site i))) =
      ∑ σ : V → G, F (fun i => σ (site i)) := by
  obtain ⟨a, b, h⟩ := he
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro σ
  simp_rw [h, mul_assoc]
  exact hF a (fun i => b (site i) * σ (site i))

/-- Necessity for all observables by the support detector of the
untwisted law modulo row shifts. No Fourier inversion is needed. -/
theorem tied_iff [Fintype (V → G)] :
    (∀ F : (I → G) → ℕ, RowInvariant row F →
      (∑ σ : V → G, F (fun i => ε i * σ (site i))) =
        ∑ σ : V → G, F (fun i => σ (site i))) ↔ Factorable row site ε := by
  classical
  constructor
  · intro h
    by_contra hn
    let F : (I → G) → ℕ := fun η => if Factorable row site η then 1 else 0
    have hi : RowInvariant row F := by
      intro a η
      simp only [F, row_change]
    have ht : ∀ σ : V → G, F (fun i => ε i * σ (site i)) = 0 :=
      fun σ => if_neg (fun hp => hn ((site_change row site ε σ).mp hp))
    have hu : ∀ σ : V → G, F (fun i => σ (site i)) = 1 :=
      fun σ => if_pos ⟨fun _ => 1, σ, fun _ => (one_mul _).symm⟩
    have he := h F hi
    simp only [ht, hu, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ] at he
    exact (Fintype.card_pos_iff.mpr ⟨fun _ : V => (1 : G)⟩).ne' he.symm
  · exact fun he F hF => tied_sum row site ε F hF he

/-- Incidence graph over physical keys. Using a set of pairs instead of
a subtype of occurrences would silently discard all parallel edges. -/
def Reads (x y : R ⊕ V) := {i : I // Sum.inl (row i) = x ∧ Sum.inr (site i) = y}

def readField : Field (Reads row site) G := fun ⦃_ _⦄ e => ε e.val

theorem incidence_iff :
    Factorable row site ε ↔
      ∃ h : R ⊕ V → G, readField row site ε =
        gauge h (readField row site (fun _ => (1 : G))) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨Sum.elim a (fun v => (b v)⁻¹), ?_⟩
    funext u v e
    rcases e with ⟨i, rfl, rfl⟩
    simp [readField, gauge, h]
  · rintro ⟨h, he⟩
    refine ⟨fun r => h (.inl r), fun v => (h (.inr v))⁻¹, fun i => ?_⟩
    have eq := congrArg (fun A : Field (Reads row site) G =>
      A (x := .inl (row i)) (y := .inr (site i)) ⟨i, rfl, rfl⟩) he
    simpa [readField, gauge] using eq

theorem unit_read {x y : R ⊕ V} (w : Walk (Reads row site) x y) :
    word (readField row site (fun _ => (1 : G))) w = 1 := by
  induction w with
  | nil => rfl
  | edge => rfl
  | rev _ ih => simp [word, ih]
  | join _ _ hp hq => simp [word, hp, hq]

/-- The complete universal repeated-read test on a connected component
is precisely the rooted closed-word test with one common conjugator. -/
theorem repeated_read_criterion [Fintype (V → G)] {r : R ⊕ V}
    (T : Routes (Reads row site) r) :
    (∀ F : (I → G) → ℕ, RowInvariant row F →
      (∑ σ : V → G, F (fun i => ε i * σ (site i))) =
        ∑ σ : V → G, F (fun i => σ (site i))) ↔
    (∀ ⦃u v⦄ (e : Reads row site u v), based T (readField row site ε) e = 1) := by
  rw [tied_iff, incidence_iff]
  constructor
  · rintro ⟨h, hp⟩ u v e
    rw [hp, based, word_gauge, unit_read]
    simp
  · intro hk
    have he : ∀ {u v} (e : Reads row site u v),
        based T (readField row site ε) e =
          1 * based T (readField row site (fun _ => (1 : G))) e * (1 : G)⁻¹ := by
      intro u v e
      rw [hk e, based, unit_read]
      simp
    obtain ⟨h, _, hp⟩ := (based_iff T _ _ (1 : G)).mp he
    exact ⟨h, hp⟩

end XuGap.Sprint18

#print axioms XuGap.Sprint18.row_change
#print axioms XuGap.Sprint18.site_change
#print axioms XuGap.Sprint18.parallel_obstruction
#print axioms XuGap.Sprint18.tied_sum
#print axioms XuGap.Sprint18.tied_iff
#print axioms XuGap.Sprint18.incidence_iff
#print axioms XuGap.Sprint18.repeated_read_criterion
#print axioms XuGap.Sprint18.unit_read
