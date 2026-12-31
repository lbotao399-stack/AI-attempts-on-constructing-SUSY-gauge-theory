import PeriodicTests.Numerator
import PeriodicTests.Bound

/-! Only the labels need to be countable. No density argument on an unbounded family of tests is used. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open LatticeDag.Xi

variable {P : Programme} {X : Auxiliary P} {G : Set Label}

theorem pointwise_of_upper (hp : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < ZP X i N)
    (hg : Submodule.span ℂ G = ⊤) (h : Upper X G) : Pointwise X := by
  refine pointwise_of_generators hg fun k V hV => positive_suffices V (positive_readings V ?_)
  intro f pf sf
  by_cases kz : k = 0
  · subst k
    simpa only [famP, List.ofFn_zero] using budget_empty X
  refine three_bounds fun c hc => ?_
  obtain ⟨C, ha⟩ := h k (Nat.pos_of_ne_zero kz) V hV f pf sf c hc
  refine ⟨C, ?_⟩
  filter_upwards [hp, ha] with i hi ai
  filter_upwards [hi, ai] with N hn an
  exact (reading_iff X _ c C hn).mpr an

theorem upper_of_pointwise (hp : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < ZP X i N)
    (h : Pointwise X) : Upper X G := by
  intro k _ V _ f _ sf c _
  let l := List.ofFn fun j => (V j, f j)
  have hs : SepP X.d (tests l) := by rw [tests, List.map_ofFn]; exact sf
  obtain ⟨C, b⟩ := budget_mul c (x := fun i N => X.corr i N l) (h l hs)
  refine ⟨C, ?_⟩
  filter_upwards [hp, b] with i hi bi
  filter_upwards [hi, bi] with N hn bn
  exact (reading_iff X l c C hn).mp ((Complex.re_le_norm _).trans bn)

theorem generator_test (pair : TwistedPair X) (hg : Submodule.span ℂ G = ⊤) :
    Upper X G ↔ Pointwise X :=
  ⟨pointwise_of_upper (positive_Z pair) hg, upper_of_pointwise (positive_Z pair)⟩

theorem countable_test (P : Programme) : ∃ G : Set Label, G.Countable ∧ Submodule.span ℂ G = ⊤ ∧
    ∀ X : Auxiliary P, TwistedPair X → (Upper X G ↔ PeriodicBound X) := by
  obtain ⟨G, count, span⟩ := label_dense
  exact ⟨G, count, span, fun _ pair => (generator_test pair span).trans pointwise_iff⟩

end PeriodicTests

#print axioms PeriodicTests.pointwise_of_upper
#print axioms PeriodicTests.upper_of_pointwise
#print axioms PeriodicTests.generator_test
#print axioms PeriodicTests.countable_test
